"""Zero-toolkit NVRTC 13.0 + nvcuda.dll ctypes wrapper for sm_89 CUDA CP^{d-1} Riemannian L-BFGS/BB.

Honors Mechanical Wall #1:
  - Zero #include in cuda/cp_packing_sm89.cu
  - Prepends Ollama cuda_v13 directory via SetDllDirectoryA + preloads nvrtc-builtins64_130.dll
  - Compiles strictly with --gpu-architecture=sm_89 (no -O3, no --use_fast_math)
  - Passes ctypes.addressof(arg) pointers to cuLaunchKernel (never byref)
  - Adaptive L-BFGS depth m(n, d) fitting <= 44 KiB default SMEM, with opt-in 96 KiB dynamic SMEM
    via cuFuncSetAttribute(CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, 98304) when requested.
"""

from __future__ import annotations

import ctypes
import os
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np

from cp_packing.core import normalize_cols

CUdevice = ctypes.c_int
CUcontext = ctypes.c_void_p
CUmodule = ctypes.c_void_p
CUfunction = ctypes.c_void_p
CUstream = ctypes.c_void_p
CUdeviceptr = ctypes.c_uint64
nvrtcProgram = ctypes.c_void_p

CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES = 8
BLOCK_THREADS = 128
DEFAULT_SMEM_LIMIT = 45056  # 44 KiB
OPTIN_SMEM_LIMIT = 98304  # 96 KiB


def _default_cu_path() -> Path:
    return Path(__file__).resolve().parents[2] / "cuda" / "cp_packing_sm89.cu"


def _locate_nvrtc_dir() -> Path:
    env_dir = os.environ.get("NVRTC_DIR")
    if env_dir:
        p = Path(env_dir)
        if (p / "nvrtc64_130_0.dll").exists():
            return p
    local_app = os.environ.get("LOCALAPPDATA", "")
    cand = Path(local_app) / "Programs" / "Ollama" / "lib" / "ollama" / "cuda_v13"
    if (cand / "nvrtc64_130_0.dll").exists():
        return cand
    raise FileNotFoundError(
        "Could not locate nvrtc64_130_0.dll. Set NVRTC_DIR or install Ollama CUDA v13 runtime."
    )


def compute_smem_bytes(d: int, n: int, lbfgs_m: int, eval_only: bool = False) -> int:
    """Exact dynamic SMEM byte budget for cp_eval_grad_kernel or cp_optimize_lbfgs_kernel."""
    dn = d * n
    if eval_only:
        n_doubles = BLOCK_THREADS + 4 * dn
    else:
        m = max(0, min(5, lbfgs_m))
        n_doubles = BLOCK_THREADS + 16 + (5 + 2 * m) * 2 * dn
    return n_doubles * 8


def adaptive_lbfgs_depth(d: int, n: int, allow_optin_96k: bool = True) -> tuple[int, int]:
    """Select L-BFGS history depth m in {0..5} and exact dynamic SMEM bytes."""
    budget = OPTIN_SMEM_LIMIT if allow_optin_96k else DEFAULT_SMEM_LIMIT
    for m in (5, 4, 3, 2, 1, 0):
        b = compute_smem_bytes(d, n, m, eval_only=False)
        if b <= budget:
            return m, b
    raise ValueError(f"Frame ({d}, {n}) exceeds SMEM budget {budget} B even at m=0")


@dataclass
class CudaOptResult:
    best_z: np.ndarray
    best_mu: float
    all_z: np.ndarray
    all_mu: np.ndarray
    final_gnorms: np.ndarray
    lbfgs_m: int
    smem_bytes: int


class CudaCpPackingEngine:
    """Persistent zero-toolkit NVRTC 13.0 + CUDA Driver API handle for cp_packing_sm89.cu."""

    def __init__(self, cu_path: Path | None = None) -> None:
        win_dll: Any = getattr(ctypes, "WinDLL", None)
        if win_dll is None:
            raise RuntimeError("CudaCpPackingEngine currently supports Windows NVRTC/nvcuda.dll only.")
        self.cu_path = cu_path or _default_cu_path()
        nvrtc_dir = _locate_nvrtc_dir()

        kernel32: Any = win_dll("kernel32", use_last_error=True)
        kernel32.SetDllDirectoryA.argtypes = [ctypes.c_char_p]
        kernel32.SetDllDirectoryA.restype = ctypes.c_int
        kernel32.SetDllDirectoryA(str(nvrtc_dir).encode("ascii"))
        os.environ["PATH"] = str(nvrtc_dir) + os.pathsep + os.environ.get("PATH", "")

        self._h_builtins: Any = win_dll(str(nvrtc_dir / "nvrtc-builtins64_130.dll"))
        self._nvrtc: Any = win_dll(str(nvrtc_dir / "nvrtc64_130_0.dll"))
        self._cuda: Any = win_dll("nvcuda.dll")
        self._bind_signatures()

        self._check_cu(self._cuda.cuInit(0), "cuInit")
        dev = CUdevice()
        self._check_cu(self._cuda.cuDeviceGet(ctypes.byref(dev), 0), "cuDeviceGet")
        name_buf = ctypes.create_string_buffer(256)
        self._check_cu(self._cuda.cuDeviceGetName(name_buf, 256, dev), "cuDeviceGetName")
        self.device_name = name_buf.value.decode("utf-8", errors="replace")

        self._ctx = CUcontext()
        self._check_cu(self._cuda.cuCtxCreate_v2(ctypes.byref(self._ctx), 0, dev), "cuCtxCreate_v2")
        self._closed = False

        cubin = self._compile_cubin(self.cu_path.read_text(encoding="utf-8"))
        self._mod = CUmodule()
        self._check_cu(self._cuda.cuModuleLoadData(ctypes.byref(self._mod), cubin), "cuModuleLoadData")

        self._fn_eval = CUfunction()
        self._fn_opt = CUfunction()
        self._check_cu(
            self._cuda.cuModuleGetFunction(ctypes.byref(self._fn_eval), self._mod, b"cp_eval_grad_kernel"),
            "cuModuleGetFunction(cp_eval_grad_kernel)",
        )
        self._check_cu(
            self._cuda.cuModuleGetFunction(ctypes.byref(self._fn_opt), self._mod, b"cp_optimize_lbfgs_kernel"),
            "cuModuleGetFunction(cp_optimize_lbfgs_kernel)",
        )
        # Opt into 96 KiB dynamic SMEM on sm_89 once at init
        self._check_cu(
            self._cuda.cuFuncSetAttribute(
                self._fn_opt, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, OPTIN_SMEM_LIMIT
            ),
            "cuFuncSetAttribute(MAX_DYNAMIC_SHARED_SIZE_BYTES)",
        )

    def _bind_signatures(self) -> None:
        n = self._nvrtc
        n.nvrtcCreateProgram.argtypes = [
            ctypes.POINTER(nvrtcProgram),
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_int,
            ctypes.c_void_p,
            ctypes.c_void_p,
        ]
        n.nvrtcCreateProgram.restype = ctypes.c_int
        n.nvrtcCompileProgram.argtypes = [nvrtcProgram, ctypes.c_int, ctypes.POINTER(ctypes.c_char_p)]
        n.nvrtcCompileProgram.restype = ctypes.c_int
        n.nvrtcGetProgramLogSize.argtypes = [nvrtcProgram, ctypes.POINTER(ctypes.c_size_t)]
        n.nvrtcGetProgramLogSize.restype = ctypes.c_int
        n.nvrtcGetProgramLog.argtypes = [nvrtcProgram, ctypes.c_char_p]
        n.nvrtcGetProgramLog.restype = ctypes.c_int
        n.nvrtcGetCUBINSize.argtypes = [nvrtcProgram, ctypes.POINTER(ctypes.c_size_t)]
        n.nvrtcGetCUBINSize.restype = ctypes.c_int
        n.nvrtcGetCUBIN.argtypes = [nvrtcProgram, ctypes.c_char_p]
        n.nvrtcGetCUBIN.restype = ctypes.c_int
        n.nvrtcDestroyProgram.argtypes = [ctypes.POINTER(nvrtcProgram)]
        n.nvrtcDestroyProgram.restype = ctypes.c_int

        c = self._cuda
        c.cuInit.argtypes = [ctypes.c_uint]
        c.cuInit.restype = ctypes.c_int
        c.cuDeviceGet.argtypes = [ctypes.POINTER(CUdevice), ctypes.c_int]
        c.cuDeviceGet.restype = ctypes.c_int
        c.cuDeviceGetName.argtypes = [ctypes.c_char_p, ctypes.c_int, CUdevice]
        c.cuDeviceGetName.restype = ctypes.c_int
        c.cuCtxCreate_v2.argtypes = [ctypes.POINTER(CUcontext), ctypes.c_uint, CUdevice]
        c.cuCtxCreate_v2.restype = ctypes.c_int
        c.cuCtxDestroy_v2.argtypes = [CUcontext]
        c.cuCtxDestroy_v2.restype = ctypes.c_int
        c.cuCtxSynchronize.argtypes = []
        c.cuCtxSynchronize.restype = ctypes.c_int
        c.cuModuleLoadData.argtypes = [ctypes.POINTER(CUmodule), ctypes.c_char_p]
        c.cuModuleLoadData.restype = ctypes.c_int
        c.cuModuleGetFunction.argtypes = [ctypes.POINTER(CUfunction), CUmodule, ctypes.c_char_p]
        c.cuModuleGetFunction.restype = ctypes.c_int
        c.cuFuncSetAttribute.argtypes = [CUfunction, ctypes.c_int, ctypes.c_int]
        c.cuFuncSetAttribute.restype = ctypes.c_int
        c.cuMemAlloc_v2.argtypes = [ctypes.POINTER(CUdeviceptr), ctypes.c_size_t]
        c.cuMemAlloc_v2.restype = ctypes.c_int
        c.cuMemFree_v2.argtypes = [CUdeviceptr]
        c.cuMemFree_v2.restype = ctypes.c_int
        c.cuMemcpyHtoD_v2.argtypes = [CUdeviceptr, ctypes.c_void_p, ctypes.c_size_t]
        c.cuMemcpyHtoD_v2.restype = ctypes.c_int
        c.cuMemcpyDtoH_v2.argtypes = [ctypes.c_void_p, CUdeviceptr, ctypes.c_size_t]
        c.cuMemcpyDtoH_v2.restype = ctypes.c_int
        c.cuLaunchKernel.argtypes = [
            CUfunction,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            CUstream,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_void_p,
        ]
        c.cuLaunchKernel.restype = ctypes.c_int

    @staticmethod
    def _check_cu(rc: int, label: str) -> None:
        if rc != 0:
            raise RuntimeError(f"CUDA Driver error in {label}: code={rc}")

    def _compile_cubin(self, src: str) -> bytes:
        prog = nvrtcProgram()
        rc = self._nvrtc.nvrtcCreateProgram(
            ctypes.byref(prog), src.encode("utf-8"), b"cp_packing_sm89.cu", 0, None, None
        )
        if rc != 0:
            raise RuntimeError(f"nvrtcCreateProgram failed: code={rc}")
        try:
            opts = (ctypes.c_char_p * 1)(b"--gpu-architecture=sm_89")
            rc = self._nvrtc.nvrtcCompileProgram(prog, 1, opts)
            log_sz = ctypes.c_size_t()
            self._nvrtc.nvrtcGetProgramLogSize(prog, ctypes.byref(log_sz))
            log_text = ""
            if log_sz.value > 1:
                buf = ctypes.create_string_buffer(log_sz.value)
                self._nvrtc.nvrtcGetProgramLog(prog, buf)
                log_text = buf.value.decode("utf-8", errors="replace")
            if rc != 0:
                raise RuntimeError(f"NVRTC compilation failed (rc={rc}):\n{log_text}")
            cubin_sz = ctypes.c_size_t()
            self._nvrtc.nvrtcGetCUBINSize(prog, ctypes.byref(cubin_sz))
            cubin_buf = ctypes.create_string_buffer(cubin_sz.value)
            self._nvrtc.nvrtcGetCUBIN(prog, cubin_buf)
            return cubin_buf.raw
        finally:
            self._nvrtc.nvrtcDestroyProgram(ctypes.byref(prog))

    def _alloc_and_copy_htod(self, arr: np.ndarray) -> CUdeviceptr:
        arr_c = np.ascontiguousarray(arr)
        dptr = CUdeviceptr()
        nbytes = max(8, arr_c.nbytes)
        self._check_cu(self._cuda.cuMemAlloc_v2(ctypes.byref(dptr), nbytes), "cuMemAlloc")
        self._check_cu(self._cuda.cuMemcpyHtoD_v2(dptr, arr_c.ctypes.data, arr_c.nbytes), "cuMemcpyHtoD")
        return dptr

    def _alloc(self, nbytes: int) -> CUdeviceptr:
        dptr = CUdeviceptr()
        self._check_cu(self._cuda.cuMemAlloc_v2(ctypes.byref(dptr), max(8, nbytes)), "cuMemAlloc")
        return dptr

    def _copy_dtoh(self, arr: np.ndarray, dptr: CUdeviceptr) -> None:
        self._check_cu(self._cuda.cuMemcpyDtoH_v2(arr.ctypes.data, dptr, arr.nbytes), "cuMemcpyDtoH")

    def _free_many(self, ptrs: list[CUdeviceptr]) -> None:
        for p in ptrs:
            if p.value:
                self._cuda.cuMemFree_v2(p)

    @staticmethod
    def _pack_col_major(z_batch: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """Pack (B, d, n) complex128 into contiguous (B, n, d) float64 arrays so col j, row r is j*d + r."""
        z_t = np.transpose(z_batch, (0, 2, 1))
        return np.ascontiguousarray(z_t.real, dtype=np.float64), np.ascontiguousarray(z_t.imag, dtype=np.float64)

    @staticmethod
    def _unpack_col_major(z_re: np.ndarray, z_im: np.ndarray, b: int, d: int, n: int) -> np.ndarray:
        zr = z_re.reshape(b, n, d).transpose(0, 2, 1)
        zi = z_im.reshape(b, n, d).transpose(0, 2, 1)
        return (zr + 1j * zi).astype(np.complex128)

    def eval_grad_batch(
        self,
        z_batch: np.ndarray,
        beta: float,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Evaluate (f_vals, grad_batch, mus) on sm_89 GPU for a batch of (B, d, n) frames."""
        z_arr = np.asarray(z_batch, dtype=np.complex128)
        if z_arr.ndim == 2:
            z_arr = z_arr[None, :, :]
        b, d, n = z_arr.shape
        if d > 8 or n > 49:
            raise ValueError(f"Unsupported dimensions ({d}, {n}); requires d <= 8, n <= 49")

        zr_h, zi_h = self._pack_col_major(z_arr)
        gr_h = np.empty_like(zr_h)
        gi_h = np.empty_like(zi_h)
        fval_h = np.empty(b, dtype=np.float64)
        mu_h = np.empty(b, dtype=np.float64)

        ptrs: list[CUdeviceptr] = []
        try:
            d_zr = self._alloc_and_copy_htod(zr_h)
            d_zi = self._alloc_and_copy_htod(zi_h)
            d_gr = self._alloc(gr_h.nbytes)
            d_gi = self._alloc(gi_h.nbytes)
            d_fv = self._alloc(fval_h.nbytes)
            d_mu = self._alloc(mu_h.nbytes)
            ptrs = [d_zr, d_zi, d_gr, d_gi, d_fv, d_mu]

            c_d = ctypes.c_int(d)
            c_n = ctypes.c_int(n)
            c_beta = ctypes.c_double(float(beta))
            params = (ctypes.c_void_p * 9)(
                ctypes.addressof(d_zr),
                ctypes.addressof(d_zi),
                ctypes.addressof(d_gr),
                ctypes.addressof(d_gi),
                ctypes.addressof(d_fv),
                ctypes.addressof(d_mu),
                ctypes.addressof(c_d),
                ctypes.addressof(c_n),
                ctypes.addressof(c_beta),
            )
            smem = compute_smem_bytes(d, n, 0, eval_only=True)
            self._check_cu(
                self._cuda.cuLaunchKernel(
                    self._fn_eval, b, 1, 1, BLOCK_THREADS, 1, 1, smem, None, params, None
                ),
                "cuLaunchKernel(cp_eval_grad_kernel)",
            )
            self._check_cu(self._cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            self._copy_dtoh(gr_h, d_gr)
            self._copy_dtoh(gi_h, d_gi)
            self._copy_dtoh(fval_h, d_fv)
            self._copy_dtoh(mu_h, d_mu)
        finally:
            self._free_many(ptrs)

        grad_batch = self._unpack_col_major(gr_h, gi_h, b, d, n)
        return fval_h, grad_batch, mu_h

    def optimize_batch(
        self,
        z_batch: np.ndarray,
        beta_schedule: tuple[float, ...] = (20.0, 100.0, 500.0, 2000.0, 8000.0),
        steps_schedule: tuple[int, ...] = (250, 300, 350, 400, 400),
        lbfgs_m: int | None = None,
        allow_optin_96k: bool = True,
    ) -> CudaOptResult:
        """Run SMEM FP64 Riemannian adaptive L-BFGS / BB homotopy across `B` replicas on sm_89."""
        z_arr = np.asarray(z_batch, dtype=np.complex128)
        if z_arr.ndim == 2:
            z_arr = z_arr[None, :, :]
        b, d, n = z_arr.shape
        if d > 8 or n > 49:
            raise ValueError(f"Unsupported dimensions ({d}, {n}); requires d <= 8, n <= 49")
        if len(beta_schedule) != len(steps_schedule):
            raise ValueError("beta_schedule and steps_schedule must have identical length")

        if lbfgs_m is None:
            m_use, smem = adaptive_lbfgs_depth(d, n, allow_optin_96k=allow_optin_96k)
        else:
            m_use = max(0, min(5, int(lbfgs_m)))
            smem = compute_smem_bytes(d, n, m_use, eval_only=False)
            if smem > OPTIN_SMEM_LIMIT:
                raise ValueError(f"Requested lbfgs_m={m_use} on ({d},{n}) needs {smem} B > 96 KiB")

        zr_h, zi_h = self._pack_col_major(z_arr)
        mu_h = np.empty(b, dtype=np.float64)
        gn_h = np.empty(b, dtype=np.float64)
        betas_h = np.asarray(beta_schedule, dtype=np.float64)
        steps_h = np.asarray(steps_schedule, dtype=np.int32)

        ptrs: list[CUdeviceptr] = []
        try:
            d_zr = self._alloc_and_copy_htod(zr_h)
            d_zi = self._alloc_and_copy_htod(zi_h)
            d_mu = self._alloc(mu_h.nbytes)
            d_gn = self._alloc(gn_h.nbytes)
            d_betas = self._alloc_and_copy_htod(betas_h)
            d_steps = self._alloc_and_copy_htod(steps_h)
            ptrs = [d_zr, d_zi, d_mu, d_gn, d_betas, d_steps]

            c_nstages = ctypes.c_int(len(beta_schedule))
            c_d = ctypes.c_int(d)
            c_n = ctypes.c_int(n)
            c_m = ctypes.c_int(m_use)
            params = (ctypes.c_void_p * 10)(
                ctypes.addressof(d_zr),
                ctypes.addressof(d_zi),
                ctypes.addressof(d_mu),
                ctypes.addressof(d_gn),
                ctypes.addressof(d_betas),
                ctypes.addressof(d_steps),
                ctypes.addressof(c_nstages),
                ctypes.addressof(c_d),
                ctypes.addressof(c_n),
                ctypes.addressof(c_m),
            )
            self._check_cu(
                self._cuda.cuLaunchKernel(
                    self._fn_opt, b, 1, 1, BLOCK_THREADS, 1, 1, smem, None, params, None
                ),
                "cuLaunchKernel(cp_optimize_lbfgs_kernel)",
            )
            self._check_cu(self._cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            self._copy_dtoh(zr_h, d_zr)
            self._copy_dtoh(zi_h, d_zi)
            self._copy_dtoh(mu_h, d_mu)
            self._copy_dtoh(gn_h, d_gn)
        finally:
            self._free_many(ptrs)

        out_z = self._unpack_col_major(zr_h, zi_h, b, d, n)
        best_idx = int(np.argmin(mu_h))
        return CudaOptResult(
            best_z=normalize_cols(out_z[best_idx]),
            best_mu=float(mu_h[best_idx]),
            all_z=out_z,
            all_mu=mu_h,
            final_gnorms=gn_h,
            lbfgs_m=m_use,
            smem_bytes=smem,
        )

    def close(self) -> None:
        if not self._closed and self._ctx.value:
            self._cuda.cuCtxDestroy_v2(self._ctx)
            self._ctx = CUcontext()
            self._closed = True

    def __enter__(self) -> CudaCpPackingEngine:
        return self

    def __exit__(self, *args: object) -> None:
        self.close()

    def __del__(self) -> None:
        try:
            self.close()
        except Exception:
            pass
