module
public import Erdos708.ElementaryPsiInteger
public import Erdos708.FloorReal

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


open Erdos708.ElementaryPsi

set_option exponentiation.threshold 2000 in
theorem log_two_cap : Real.log 2 ≤ 347/500 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ (501/500)^347 by
      rw [div_pow,le_div_iff₀ (by positivity : (0:ℝ) < 500^347)]
      exact_mod_cast (by decide +kernel : (2:ℕ)*500^347 ≤ 501^347))
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<501/500)]

theorem lcm_log_cap (n : ℕ) : Real.log (lcmUpto n) ≤ 1.4*n := by
  have h0 : 0 < (lcmUpto n:ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (lcmUpto_ne_zero n))
  have hh : (lcmUpto n:ℝ)^125 ≤ 2^(252*n) := by exact_mod_cast psi_integer n
  have hl := Real.log_le_log (pow_pos h0 _) hh
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  linarith only [hl,mul_le_mul_of_nonneg_left log_two_cap (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

/-- Every positive integer through n divides the one lcm. Thus
nonnegative divisor weights transfer the integer bound directly.
No regrouping by prime powers or analytic Chebyshev theorem needed. -/
theorem mass_of_divisors {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hl : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = Real.log n) :
    MassBound a 1.4 := by
  intro X hx
  let n := ⌊X⌋₊
  have hs : rows X ⊆ (lcmUpto n).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨Finset.dvd_lcm (f:=id) hd,lcmUpto_ne_zero _⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ ↦ ha d)).trans
  rw [hl _ (Nat.pos_of_ne_zero (lcmUpto_ne_zero n))]
  exact (lcm_log_cap n).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by norm_num))


end
end Erdos708.FloorKernels

