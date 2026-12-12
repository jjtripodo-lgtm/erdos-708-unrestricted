module
public import Erdos708.SlimExponential
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section


set_option warningAsError true
namespace Erdos708.Buchstab
open Filter Real Topology

private theorem value_exp (n : ℕ) :
    value (fun m => Real.exp (-1/(m:ℝ))) n = Real.exp (-(harmonic n:ℝ)) := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value,ih,← Real.exp_add,harmonic_succ]
    push_cast
    congr 1
    ring

theorem actual_euler_value : EulerValue (Real.exp (-Real.eulerMascheroniConstant)) := by
  refine ⟨_,exponential_calibrated,?_⟩
  have ht := Real.tendsto_harmonic_sub_log.neg.rexp
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨N+1,fun n hn => ?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hu := hN n (by omega)
  change dist (Real.exp (-((harmonic n:ℝ)-log n)))
    (Real.exp (-Real.eulerMascheroniConstant)) < ε at hu
  rw [neg_sub,sub_eq_add_neg (Real.log n),Real.exp_add,Real.exp_log hn',Real.dist_eq] at hu
  dsimp only
  rw [value_exp]
  exact hu.le

end Erdos708.Buchstab
