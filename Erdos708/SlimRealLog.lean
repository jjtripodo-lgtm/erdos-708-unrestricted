module
public import Erdos708.SlimSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


set_option warningAsError true
namespace Erdos708.Slim
open Real Finset

theorem actual_series : LogSeries Real.log where
  div := fun hx hy => Real.log_div hx.ne' hy.ne'
  pow := Real.log_pow 2
  lower := fun h₀ h₁ => Real.sum_range_le_log_div h₀ h₁ 20
  upper := fun h₀ h₁ => Real.log_div_le_sum_range_add h₀ h₁ 20

theorem actual_log_bounds {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 1000) :
    (loLog x:ℝ)/S ≤ Real.log x ∧ Real.log x ≤ (hiLog x:ℝ)/S :=
  log_bounds actual_series hx hx'

theorem actual_local (x : ℝ) (hx : 1 ≤ x) :
    let z := 1/(2*x+1)
    2*z ≤ log (x+1)-log x ∧ log (x+1)-log x ≤ 2*z+2*z^3/3+2*z^5/(1-z^2) := by
  let z := 1/(2*x+1)
  have hx' : 0 < x := by linarith
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z < 1 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*x+1)).mpr
    linarith
  have hr : (1+z)/(1-z) = (x+1)/x := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).mpr
    unfold z
    field_simp
    ring
  have hl := Real.sum_range_le_log_div hz hz' 1
  have hu := Real.log_div_le_sum_range_add hz hz' 2
  rw [hr, Real.log_div (by positivity) hx'.ne'] at hl hu
  norm_num [Finset.sum_range_succ] at hl hu
  change 2*z ≤ _ ∧ _ ≤ 2*z+2*z^3/3+2*z^5/(1-z^2)
  exact ⟨by linarith only [hl], by rw [mul_div_assoc 2 (z^5)]; linarith only [hu]⟩

end Erdos708.Slim
