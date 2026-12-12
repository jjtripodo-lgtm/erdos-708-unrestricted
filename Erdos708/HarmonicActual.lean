module
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Erdos708.SlimRealLog
public import Erdos708.HarmonicFloor

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


open Real

theorem harmonic_remainder {x : ℝ} (hx : 300 < x) :
    |x*(harmonic x - Real.log x - Real.eulerMascheroniConstant)| ≤ 58/100 := by
  have hk : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  rw [harmonic_cast]
  apply floor_transfer hx
  apply Slim.bracket_all ⌊x⌋₊ hk (H:=fun n ↦ (_root_.harmonic n:ℝ))
    (L:=Real.log) _ _ Slim.actual_local
  · intro n
    rw [harmonic_succ]
    push_cast
    ring
  intro n hn
  have hp : 0 < n := hk.trans hn
  have hpos : (0:ℝ) < n := by exact_mod_cast hp
  have h1 := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  rw [eulerMascheroniSeq',ite_eq_right hp.ne'] at h1
  refine ⟨h1.le,?_⟩
  have h2 := eulerMascheroniSeq_lt_eulerMascheroniConstant n
  unfold eulerMascheroniSeq at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) hpos.ne',
    show ((n:ℝ)+1)/n-1=1/(n:ℝ) by field_simp;ring] at h3
  linarith only [h2,h3]


end
end Erdos708.FloorKernels

