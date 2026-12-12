module
public import Erdos708.FloorTail
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


theorem real_log_laws : LogLaws Real.log where
  one := Real.log_one
  mono := fun hx h => Real.log_le_log hx h
  tangent := by
    intro x y hx hy
    have hh := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at hh
    have ht := mul_le_mul_of_nonneg_left hh hx.le
    rw [mul_sub x (y/x), mul_one, mul_div_cancel₀ _ hx.ne'] at ht
    exact ht
  ratio := fun hx hy => Real.log_div hx.ne' hy.ne'

theorem cap_real : Real.log 250000 ≤ 13 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<250000)
    (show (250000:ℝ) ≤ (209/200)^288 by
      rw [show (288:ℕ) = 16*18 by decide,pow_mul]
      exact le_trans (show (250000:ℝ) ≤ 2^18 by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by norm_num) 18))
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<209/200)]

theorem real_factorial {X : ℝ} (hx : 250000 ≤ X) :
    FactorialControl (fun n => Real.log n) Real.log X (Real.log X) (14/250000) :=
  factorial_bound real_log_laws cap_real hx

theorem real_elementary {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hl : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = Real.log n)
    (hm : MassBound a 1.4) : Elementary a Real.log :=
  ⟨ha, hl, hm, real_log_laws, cap_real⟩

theorem elementary_signed_bounds {γ X : ℝ} {a : ℕ → ℝ}
    (C : FloorCertificate Real.log γ)
    (H : Elementary a Real.log) (hx : 250000 ≤ X) :
    |E a X (Real.log X) γ| ≤ 0.11 ∧
    (-0.292 ≤ tail Real.log 250000 - F a (fun n => Real.log n) X (Real.log X) γ ∧
      tail Real.log 250000 - F a (fun n => Real.log n) X (Real.log X) γ ≤ -0.231) ∧
    (0.916*X ≤ ∑ n ∈ rows X, a n ∧ (∑ n ∈ rows X, a n) ≤ 1.081*X) :=
  ⟨C.first_bound H hx, C.second_bound H hx (real_log_laws.tail_bound cap_real hx),
    C.psi_bound H hx⟩

end
end Erdos708.FloorKernels
