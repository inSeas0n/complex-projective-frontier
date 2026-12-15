// Zero-header SMEM FP64 sm_89 CUDA Riemannian Adaptive-Depth L-BFGS & BB Engine
// for Complex Projective Packings in CP^{d-1} (d <= 8, n <= 49).
//
// Mechanical Wall #1: ZERO #include directives. Compiled dynamically via NVRTC 13.0
// (--gpu-architecture=sm_89) and launched via nvcuda.dll (ctypes).
// Pinned convention: Z has shape (d, n) column-major (col j, row r at j * d + r),
// c_{ij} = z_i^* z_j, ||z_i||_2 = 1.

#define MAX_D 8
#define MAX_M 5
#define BLOCK_THREADS 128

__device__ __forceinline__ double block_reduce_max(double val, double* red) {
    int tid = threadIdx.x;
    red[tid] = val;
    __syncthreads();
    for (int stride = BLOCK_THREADS >> 1; stride > 0; stride >>= 1) {
        if (tid < stride) {
            double o = red[tid + stride];
            if (o > red[tid]) red[tid] = o;
        }
        __syncthreads();
    }
    return red[0];
}

__device__ __forceinline__ double block_reduce_sum(double val, double* red) {
    int tid = threadIdx.x;
    red[tid] = val;
    __syncthreads();
    for (int stride = BLOCK_THREADS >> 1; stride > 0; stride >>= 1) {
        if (tid < stride) {
            red[tid] += red[tid + stride];
        }
        __syncthreads();
    }
    return red[0];
}

__device__ __forceinline__ void decode_pair(int p, int n, int& i_out, int& j_out) {
    // Decode linear upper-triangular index p in [0, n*(n-1)/2) to (i, j) with 0 <= i < j < n
    double b = (double)(2 * n - 1);
    double disc = b * b - 8.0 * (double)p;
    int i = (int)(0.5 * (b - sqrt(fmax(disc, 0.0))));
    while ((i + 1) * (2 * n - 2 - i) / 2 <= p) ++i;
    while (i * (2 * n - 1 - i) / 2 > p) --i;
    int row_start = i * (2 * n - 1 - i) / 2;
    i_out = i;
    j_out = i + 1 + (p - row_start);
}

__device__ __forceinline__ void normalize_frame_smem(
    double* z_re, double* z_im, int d, int n
) {
    int tid = threadIdx.x;
    for (int j = tid; j < n; j += BLOCK_THREADS) {
        int base = j * d;
        double n2 = 0.0;
        for (int r = 0; r < d; ++r) {
            double ar = z_re[base + r];
            double ai = z_im[base + r];
            n2 += ar * ar + ai * ai;
        }
        double inv = (n2 > 1e-30) ? (1.0 / sqrt(n2)) : 0.0;
        for (int r = 0; r < d; ++r) {
            z_re[base + r] *= inv;
            z_im[base + r] *= inv;
        }
    }
    __syncthreads();
}

__device__ __forceinline__ void project_horizontal_smem(
    const double* z_re, const double* z_im,
    double* v_re, double* v_im,
    int d, int n
) {
    // Horizontal vector transport / tangent projection: v_j <- v_j - (z_j^* v_j) z_j
    int tid = threadIdx.x;
    for (int j = tid; j < n; j += BLOCK_THREADS) {
        int base = j * d;
        double ip_re = 0.0;
        double ip_im = 0.0;
        for (int r = 0; r < d; ++r) {
            double zr = z_re[base + r];
            double zi = z_im[base + r];
            double vr = v_re[base + r];
            double vi = v_im[base + r];
            ip_re += zr * vr + zi * vi;
            ip_im += zr * vi - zi * vr;
        }
        for (int r = 0; r < d; ++r) {
            double zr = z_re[base + r];
            double zi = z_im[base + r];
            v_re[base + r] -= (zr * ip_re - zi * ip_im);
            v_im[base + r] -= (zr * ip_im + zi * ip_re);
        }
    }
    __syncthreads();
}

__device__ __forceinline__ double real_inner_smem(
    const double* a_re, const double* a_im,
    const double* b_re, const double* b_im,
    int dn, double* red
) {
    int tid = threadIdx.x;
    double acc = 0.0;
    for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
        acc += a_re[idx] * b_re[idx] + a_im[idx] * b_im[idx];
    }
    return block_reduce_sum(acc, red);
}

__device__ void eval_obj_and_opt_grad(
    const double* z_re, const double* z_im,
    double* g_re, double* g_im,
    int d, int n, double beta,
    int compute_grad,
    double* red,
    double& f_val_out, double& m2_max_out
) {
    int tid = threadIdx.x;
    int n_pairs = n * (n - 1) / 2;

    // Pass 1: exact max squared coherence m2_max over all i < j
    double local_max = -1.0;
    for (int p = tid; p < n_pairs; p += BLOCK_THREADS) {
        int i, j;
        decode_pair(p, n, i, j);
        int bi = i * d;
        int bj = j * d;
        double cr = 0.0;
        double ci = 0.0;
        for (int r = 0; r < d; ++r) {
            double air = z_re[bi + r];
            double aii = z_im[bi + r];
            double ajr = z_re[bj + r];
            double aji = z_im[bj + r];
            cr += air * ajr + aii * aji;
            ci += air * aji - aii * ajr;
        }
        double m2 = cr * cr + ci * ci;
        if (m2 > local_max) local_max = m2;
    }
    double m2_max = block_reduce_max(local_max, red);

    // Pass 2: max-shifted sum_exp = sum_{i<j} exp(beta * (|c_{ij}|^2 - m2_max))
    double local_sum = 0.0;
    for (int p = tid; p < n_pairs; p += BLOCK_THREADS) {
        int i, j;
        decode_pair(p, n, i, j);
        int bi = i * d;
        int bj = j * d;
        double cr = 0.0;
        double ci = 0.0;
        for (int r = 0; r < d; ++r) {
            double air = z_re[bi + r];
            double aii = z_im[bi + r];
            double ajr = z_re[bj + r];
            double aji = z_im[bj + r];
            cr += air * ajr + aii * aji;
            ci += air * aji - aii * ajr;
        }
        double m2 = cr * cr + ci * ci;
        double sh = beta * (m2 - m2_max);
        if (sh < -700.0) sh = -700.0;
        if (sh > 0.0) sh = 0.0;
        local_sum += exp(sh);
    }
    double z_sum = block_reduce_sum(local_sum, red);
    double safe_sum = (z_sum > 1e-300) ? z_sum : 1e-300;
    f_val_out = m2_max + log(safe_sum) / beta;
    m2_max_out = m2_max;

    if (!compute_grad) return;

    // Pass 3: exact horizontal gradient column-by-column (zero atomicAdd)
    double inv_sum = 1.0 / safe_sum;
    for (int i = tid; i < n; i += BLOCK_THREADS) {
        int bi = i * d;
        double zi_r[MAX_D];
        double zi_i[MAX_D];
        double gr[MAX_D];
        double gi[MAX_D];
        for (int r = 0; r < d; ++r) {
            zi_r[r] = z_re[bi + r];
            zi_i[r] = z_im[bi + r];
            gr[r] = 0.0;
            gi[r] = 0.0;
        }
        for (int j = 0; j < n; ++j) {
            if (j == i) continue;
            int bj = j * d;
            double cr = 0.0;
            double ci = 0.0;
            for (int r = 0; r < d; ++r) {
                double ajr = z_re[bj + r];
                double aji = z_im[bj + r];
                cr += zi_r[r] * ajr + zi_i[r] * aji;
                ci += zi_r[r] * aji - zi_i[r] * ajr;
            }
            double m2 = cr * cr + ci * ci;
            double sh = beta * (m2 - m2_max);
            if (sh < -700.0) sh = -700.0;
            if (sh > 0.0) sh = 0.0;
            double w2 = 2.0 * exp(sh) * inv_sum;
            // nabla^{CP}_{z_i} |c_{ij}|^2 = 2 * (conj(c_{ij}) * z_j - m2 * z_i)
            for (int r = 0; r < d; ++r) {
                double ajr = z_re[bj + r];
                double aji = z_im[bj + r];
                gr[r] += w2 * (cr * ajr + ci * aji - m2 * zi_r[r]);
                gi[r] += w2 * (cr * aji - ci * ajr - m2 * zi_i[r]);
            }
        }
        // Project out O(1e-16) radial + phase residual for exact CP^{d-1} horizontality
        double ip_re = 0.0;
        double ip_im = 0.0;
        for (int r = 0; r < d; ++r) {
            ip_re += zi_r[r] * gr[r] + zi_i[r] * gi[r];
            ip_im += zi_r[r] * gi[r] - zi_i[r] * gr[r];
        }
        for (int r = 0; r < d; ++r) {
            g_re[bi + r] = gr[r] - (zi_r[r] * ip_re - zi_i[r] * ip_im);
            g_im[bi + r] = gi[r] - (zi_r[r] * ip_im + zi_i[r] * ip_re);
        }
    }
    __syncthreads();
}

extern "C" __global__ void cp_eval_grad_kernel(
    const double* __restrict__ in_z_re,
    const double* __restrict__ in_z_im,
    double* __restrict__ out_g_re,
    double* __restrict__ out_g_im,
    double* __restrict__ out_fval,
    double* __restrict__ out_mu,
    int d,
    int n,
    double beta
) {
    extern __shared__ double smem[];
    int rep = blockIdx.x;
    int tid = threadIdx.x;
    int dn = d * n;

    double* red = smem;
    double* z_re = red + BLOCK_THREADS;
    double* z_im = z_re + dn;
    double* g_re = z_im + dn;
    double* g_im = g_re + dn;

    int base = rep * dn;
    for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
        z_re[idx] = in_z_re[base + idx];
        z_im[idx] = in_z_im[base + idx];
    }
    __syncthreads();

    normalize_frame_smem(z_re, z_im, d, n);

    double f_val = 0.0;
    double m2_max = 0.0;
    eval_obj_and_opt_grad(z_re, z_im, g_re, g_im, d, n, beta, 1, red, f_val, m2_max);

    for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
        out_g_re[base + idx] = g_re[idx];
        out_g_im[base + idx] = g_im[idx];
    }
    if (tid == 0) {
        out_fval[rep] = f_val;
        out_mu[rep] = sqrt(fmax(m2_max, 0.0));
    }
}

extern "C" __global__ void cp_optimize_lbfgs_kernel(
    double* __restrict__ io_z_re,
    double* __restrict__ io_z_im,
    double* __restrict__ out_best_mu,
    double* __restrict__ out_final_gnorm,
    const double* __restrict__ beta_sched,
    const int* __restrict__ steps_sched,
    int n_stages,
    int d,
    int n,
    int lbfgs_m
) {
    extern __shared__ double smem[];
    int rep = blockIdx.x;
    int tid = threadIdx.x;
    int dn = d * n;
    int m = (lbfgs_m > MAX_M) ? MAX_M : ((lbfgs_m < 0) ? 0 : lbfgs_m);

    // Partition dynamic shared memory:
    //   red[128], rho_hist[8], alpha_hist[8],
    //   z_re, z_im, g_re, g_im, zt_re, zt_im, q_re, q_im, best_re, best_im,
    //   s_re[m*dn], s_im[m*dn], y_re[m*dn], y_im[m*dn]
    double* ptr = smem;
    double* red = ptr;        ptr += BLOCK_THREADS;
    double* rho_hist = ptr;   ptr += 8;
    double* alpha_hist = ptr; ptr += 8;
    double* z_re = ptr;       ptr += dn;
    double* z_im = ptr;       ptr += dn;
    double* g_re = ptr;       ptr += dn;
    double* g_im = ptr;       ptr += dn;
    double* zt_re = ptr;      ptr += dn;
    double* zt_im = ptr;      ptr += dn;
    double* q_re = ptr;       ptr += dn;
    double* q_im = ptr;       ptr += dn;
    double* best_re = ptr;    ptr += dn;
    double* best_im = ptr;    ptr += dn;
    double* s_re_all = ptr;   ptr += m * dn;
    double* s_im_all = ptr;   ptr += m * dn;
    double* y_re_all = ptr;   ptr += m * dn;
    double* y_im_all = ptr;

    int base = rep * dn;
    for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
        double zr = io_z_re[base + idx];
        double zi = io_z_im[base + idx];
        z_re[idx] = zr;
        z_im[idx] = zi;
        best_re[idx] = zr;
        best_im[idx] = zi;
    }
    __syncthreads();

    normalize_frame_smem(z_re, z_im, d, n);
    for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
        best_re[idx] = z_re[idx];
        best_im[idx] = z_im[idx];
    }
    __syncthreads();

    double best_m2 = 1e30;
    double gnorm_final = 0.0;

    for (int st = 0; st < n_stages; ++st) {
        double beta = beta_sched[st];
        int max_steps = steps_sched[st];
        int hist_head = 0;
        int hist_len = 0;
        double bb_step = 0.25;
        double gamma_scale = 1.0;

        double f_val = 0.0;
        double m2_cur = 0.0;
        eval_obj_and_opt_grad(z_re, z_im, g_re, g_im, d, n, beta, 1, red, f_val, m2_cur);
        if (m2_cur < best_m2) {
            best_m2 = m2_cur;
            for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                best_re[idx] = z_re[idx];
                best_im[idx] = z_im[idx];
            }
            __syncthreads();
        }

        for (int it = 0; it < max_steps; ++it) {
            double g2 = real_inner_smem(g_re, g_im, g_re, g_im, dn, red);
            double gnorm = sqrt(fmax(g2, 0.0));
            gnorm_final = gnorm;
            if (gnorm < 1e-13) break;

            // Compute search direction q = -H_k * g
            for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                q_re[idx] = g_re[idx];
                q_im[idx] = g_im[idx];
            }
            __syncthreads();

            if (m > 0 && hist_len > 0) {
                // Two-loop L-BFGS recursion (newest to oldest)
                for (int k = 0; k < hist_len; ++k) {
                    int slot = (hist_head + m - 1 - k) % m;
                    double* sk_r = s_re_all + slot * dn;
                    double* sk_i = s_im_all + slot * dn;
                    double* yk_r = y_re_all + slot * dn;
                    double* yk_i = y_im_all + slot * dn;
                    double sq = real_inner_smem(sk_r, sk_i, q_re, q_im, dn, red);
                    double a_k = rho_hist[slot] * sq;
                    if (tid == 0) alpha_hist[k] = a_k;
                    __syncthreads();
                    double ak_val = alpha_hist[k];
                    for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                        q_re[idx] -= ak_val * yk_r[idx];
                        q_im[idx] -= ak_val * yk_i[idx];
                    }
                    __syncthreads();
                }
                for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                    q_re[idx] *= gamma_scale;
                    q_im[idx] *= gamma_scale;
                }
                __syncthreads();
                // Oldest to newest
                for (int k = hist_len - 1; k >= 0; --k) {
                    int slot = (hist_head + m - 1 - k) % m;
                    double* sk_r = s_re_all + slot * dn;
                    double* sk_i = s_im_all + slot * dn;
                    double* yk_r = y_re_all + slot * dn;
                    double* yk_i = y_im_all + slot * dn;
                    double yq = real_inner_smem(yk_r, yk_i, q_re, q_im, dn, red);
                    double b_k = rho_hist[slot] * yq;
                    double diff = alpha_hist[k] - b_k;
                    for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                        q_re[idx] += diff * sk_r[idx];
                        q_im[idx] += diff * sk_i[idx];
                    }
                    __syncthreads();
                }
                for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                    q_re[idx] = -q_re[idx];
                    q_im[idx] = -q_im[idx];
                }
                __syncthreads();
            } else {
                // Barzilai-Borwein / Steepest descent direction
                double sc = (m == 0) ? bb_step : fmin(0.25, 0.25 / fmax(1.0, gnorm));
                for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                    q_re[idx] = -sc * g_re[idx];
                    q_im[idx] = -sc * g_im[idx];
                }
                __syncthreads();
            }

            // Ensure q is horizontal and strictly a descent direction
            project_horizontal_smem(z_re, z_im, q_re, q_im, d, n);
            double dg = real_inner_smem(g_re, g_im, q_re, q_im, dn, red);
            double q2 = real_inner_smem(q_re, q_im, q_re, q_im, dn, red);
            if (!(dg < -1e-14 * gnorm * sqrt(fmax(q2, 0.0)))) {
                hist_len = 0;
                hist_head = 0;
                double sc = 0.2 / fmax(1.0, gnorm);
                for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                    q_re[idx] = -sc * g_re[idx];
                    q_im[idx] = -sc * g_im[idx];
                }
                __syncthreads();
                dg = -sc * g2;
            }

            // Armijo backtracking line search on CP^{d-1}
            double alpha = 1.0;
            double f_try = f_val;
            double m2_try = m2_cur;
            int accepted = 0;
            for (int bt = 0; bt < 16; ++bt) {
                for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                    zt_re[idx] = z_re[idx] + alpha * q_re[idx];
                    zt_im[idx] = z_im[idx] + alpha * q_im[idx];
                }
                __syncthreads();
                normalize_frame_smem(zt_re, zt_im, d, n);
                eval_obj_and_opt_grad(zt_re, zt_im, 0, 0, d, n, beta, 0, red, f_try, m2_try);
                if (f_try <= f_val + 1e-4 * alpha * dg || m2_try < best_m2) {
                    accepted = 1;
                    break;
                }
                alpha *= 0.5;
            }
            if (!accepted) {
                hist_len = 0;
                hist_head = 0;
                bb_step *= 0.25;
                if (bb_step < 1e-10) break;
                continue;
            }

            // Save old gradient into q_re/q_im temporarily (or compute s directly before overwriting z)
            // Compute raw displacement s = z_try - z in q_re/q_im? Wait: we need both z_old and g_old!
            // With m > 0: store s directly into next slot of s_hist, and store g_old into q_re/q_im!
            int next_slot = (m > 0) ? hist_head : 0;
            if (m > 0) {
                double* s_new_r = s_re_all + next_slot * dn;
                double* s_new_i = s_im_all + next_slot * dn;
                for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                    s_new_r[idx] = zt_re[idx] - z_re[idx];
                    s_new_i[idx] = zt_im[idx] - z_im[idx];
                    q_re[idx] = g_re[idx];
                    q_im[idx] = g_im[idx];
                    z_re[idx] = zt_re[idx];
                    z_im[idx] = zt_im[idx];
                }
                __syncthreads();
                // Evaluate new gradient g_new into g_re, g_im
                eval_obj_and_opt_grad(z_re, z_im, g_re, g_im, d, n, beta, 1, red, f_val, m2_cur);
                // Transport s_new and g_old (in q) to T_{z_new} CP^{d-1}
                project_horizontal_smem(z_re, z_im, s_new_r, s_new_i, d, n);
                project_horizontal_smem(z_re, z_im, q_re, q_im, d, n);
                double* y_new_r = y_re_all + next_slot * dn;
                double* y_new_i = y_im_all + next_slot * dn;
                for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                    y_new_r[idx] = g_re[idx] - q_re[idx];
                    y_new_i[idx] = g_im[idx] - q_im[idx];
                }
                __syncthreads();

                // Transport all previously stored history vectors to T_{z_new} CP^{d-1}
                for (int k = 0; k < hist_len; ++k) {
                    int slot = (hist_head + m - 1 - k) % m;
                    if (slot == next_slot) continue;
                    project_horizontal_smem(z_re, z_im, s_re_all + slot * dn, s_im_all + slot * dn, d, n);
                    project_horizontal_smem(z_re, z_im, y_re_all + slot * dn, y_im_all + slot * dn, d, n);
                }

                // Cautious curvature check: s^T y > 1e-12 * ||s|| * ||y||
                double sy = real_inner_smem(s_new_r, s_new_i, y_new_r, y_new_i, dn, red);
                double ss = real_inner_smem(s_new_r, s_new_i, s_new_r, s_new_i, dn, red);
                double yy = real_inner_smem(y_new_r, y_new_i, y_new_r, y_new_i, dn, red);
                if (sy > 1e-12 * sqrt(fmax(ss, 1e-30) * fmax(yy, 1e-30)) && yy > 1e-30) {
                    if (tid == 0) rho_hist[next_slot] = 1.0 / sy;
                    __syncthreads();
                    gamma_scale = fmin(2.0, fmax(1e-7, sy / yy));
                    hist_head = (hist_head + 1) % m;
                    if (hist_len < m) ++hist_len;
                }
            } else {
                // Pure BB mode (m == 0): q holds step = alpha * q_old, reuse zt for g_old
                for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                    double sr = zt_re[idx] - z_re[idx];
                    double si = zt_im[idx] - z_im[idx];
                    z_re[idx] = zt_re[idx];
                    z_im[idx] = zt_im[idx];
                    q_re[idx] = sr;
                    q_im[idx] = si;
                    zt_re[idx] = g_re[idx];
                    zt_im[idx] = g_im[idx];
                }
                __syncthreads();
                eval_obj_and_opt_grad(z_re, z_im, g_re, g_im, d, n, beta, 1, red, f_val, m2_cur);
                project_horizontal_smem(z_re, z_im, q_re, q_im, d, n);
                project_horizontal_smem(z_re, z_im, zt_re, zt_im, d, n);
                for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                    zt_re[idx] = g_re[idx] - zt_re[idx];
                    zt_im[idx] = g_im[idx] - zt_im[idx];
                }
                __syncthreads();
                double sy = real_inner_smem(q_re, q_im, zt_re, zt_im, dn, red);
                double ss = real_inner_smem(q_re, q_im, q_re, q_im, dn, red);
                double yy = real_inner_smem(zt_re, zt_im, zt_re, zt_im, dn, red);
                if (sy > 1e-12 * sqrt(fmax(ss, 1e-30) * fmax(yy, 1e-30))) {
                    bb_step = fmin(2.0, fmax(1e-7, ss / sy));
                } else {
                    bb_step = fmin(0.25, 0.2 / fmax(1.0, gnorm));
                }
            }

            if (m2_cur < best_m2) {
                best_m2 = m2_cur;
                for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
                    best_re[idx] = z_re[idx];
                    best_im[idx] = z_im[idx];
                }
                __syncthreads();
            }
        }
    }

    // Write strictly best coherence frame back to global memory
    for (int idx = tid; idx < dn; idx += BLOCK_THREADS) {
        io_z_re[base + idx] = best_re[idx];
        io_z_im[base + idx] = best_im[idx];
    }
    if (tid == 0) {
        out_best_mu[rep] = sqrt(fmax(best_m2, 0.0));
        out_final_gnorm[rep] = gnorm_final;
    }
}
