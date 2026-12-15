import ComplexProjective

/-!
# Modular Exact Record Certificate: GameofSloanes `(d=4, n=11)`

Pure `Init`-only Lean 4.36.0 exact BigInt certificate verifying that our `10^8`-grid
Gaussian-integer witness strictly beats the live `gnikylime/GameofSloanes` world record
`table_mu = 0.42514727` (`mu^2 < (1807502011884529/10000000000000000)`).
-/

namespace Cert_GoS_4x11

open ComplexProjective

def witness : Fin 11 → GVec 4 := fun i r =>
  match i.val, r.val with
  | 0, 0 => ⟨28390229, 36349744⟩
  | 0, 1 => ⟨-11022210, 14998070⟩
  | 0, 2 => ⟨53033347, 68087360⟩
  | 0, 3 => ⟨8464848, 2486310⟩
  | 1, 0 => ⟨52678730, 10069148⟩
  | 1, 1 => ⟨25699349, 20395786⟩
  | 1, 2 => ⟨2354468, 34748509⟩
  | 1, 3 => ⟨-32650804, 61384377⟩
  | 2, 0 => ⟨3196266, -37769948⟩
  | 2, 1 => ⟨4253693, 52162973⟩
  | 2, 2 => ⟨10536369, -16572647⟩
  | 2, 3 => ⟨-3466570, -73664513⟩
  | 3, 0 => ⟨2190972, -27479628⟩
  | 3, 1 => ⟨30344162, 80621227⟩
  | 3, 2 => ⟨28570285, 18195798⟩
  | 3, 3 => ⟨20698627, 15612104⟩
  | 4, 0 => ⟨70425578, -61031042⟩
  | 4, 1 => ⟨-7697174, 21828937⟩
  | 4, 2 => ⟨-9403121, -7971544⟩
  | 4, 3 => ⟨-24948802, 2300869⟩
  | 5, 0 => ⟨711994, -49821295⟩
  | 5, 1 => ⟨-52793711, -19633873⟩
  | 5, 2 => ⟨12988781, -26344934⟩
  | 5, 3 => ⟨-44773889, -38434382⟩
  | 6, 0 => ⟨21435581, -22636349⟩
  | 6, 1 => ⟨73029438, 7014975⟩
  | 6, 2 => ⟨-56618704, -2359889⟩
  | 6, 3 => ⟨-1995684, 20745445⟩
  | 7, 0 => ⟨17355942, 55465631⟩
  | 7, 1 => ⟨51021706, 3341961⟩
  | 7, 2 => ⟨37306821, -36077132⟩
  | 7, 3 => ⟨-21289668, 29348655⟩
  | 8, 0 => ⟨32755122, 25843689⟩
  | 8, 1 => ⟨14126432, -51736823⟩
  | 8, 2 => ⟨38088013, 23119431⟩
  | 8, 3 => ⟨-58139320, -4191106⟩
  | 9, 0 => ⟨12342252, -33193689⟩
  | 9, 1 => ⟨-7136292, -25353558⟩
  | 9, 2 => ⟨-39758278, 46108091⟩
  | 9, 3 => ⟨-64485061, -13679123⟩
  | 10, 0 => ⟨52140053, 3727280⟩
  | 10, 1 => ⟨2074311, 30879308⟩
  | 10, 2 => ⟨-57290480, 40795244⟩
  | 10, 3 => ⟨35029745, -11668498⟩
  | _, _ => ⟨0, 0⟩

def exactNum : Int := 18075001163534926902490134149633
def exactDen : Int := 100000001203020862010137332387785
def gosTableMuSqNum : Int := 1807502011884529
def gosTableMuSqDen : Int := 10000000000000000

theorem witness_all_nonzero :
    ∀ i : Fin 11, 0 < gNorm2 (witness i) := by
  decide

theorem witness_coherence_cert :
    ∀ i j : Fin 11, i.val < j.val →
      exactDen * gOverlap2 (witness i) (witness j) ≤
      exactNum * (gNorm2 (witness i) * gNorm2 (witness j)) := by
  decide

theorem witness_strictly_beats_gos_table :
    exactNum * gosTableMuSqDen < gosTableMuSqNum * exactDen := by
  decide

end Cert_GoS_4x11
