module
public import Erdos708.MomentOffset

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section

structure EulerData (a : ℕ → ℝ) (κ γ : ℝ) : Prop where
  weights : Weights a
  positive : 0 < κ
  normalize : Real.log κ = -γ
  trunc : Truncation a
  exactA : ∀ n : ℕ, 250000 ≤ n →
    |Real.log n * (Cancel.A a n - Real.log (Real.log n) - γ) - Signed a γ n| ≤ 0.061/Real.log n
  small : ∀ n : ℕ, 250000 ≤ n → |Signed a γ n| ≤ 11/100
  bounded : ∀ n : ℕ, 250000 ≤ n →
    -292/1000 ≤ tail Real.log 250000 - Primitive a γ n ∧
      tail Real.log 250000 - Primitive a γ n ≤ -231/1000

namespace EulerData
variable {a : ℕ → ℝ} {κ γ : ℝ}

theorem endpoint {n : ℕ} (P : EulerData a κ γ) (hn : 250000 ≤ n) (hp : (n+1).Prime)
    (H : Edge (density (n+1)/κ) (density n/κ) (n+1:ℕ)) :
    High (density (n+1)/κ) (density n/κ) (n+1:ℕ) (Real.log (n+1:ℕ)) (Signed a γ (n+1)) := by
  have h0 : (250000:ℝ) < ↑(n+1:ℕ) := by exact_mod_cast (show 250000 < n+1 by omega)
  have hl := log_floor h0.le
  have hx : 0 < Real.log (n+1:ℕ) := by linarith only [hl]
  have hn' : 250000 ≤ n+1 := by omega
  have hs := P.small _ hn'
  obtain ⟨h1,h2⟩ := abs_le.mp (P.exactA _ hn')
  refine ⟨H,h0,hl,log_square h0.le,hs,?_,?_⟩
  · apply lower_offset hx (H.pos.trans_le H.order)
    rw [log_offset P.positive P.normalize _ hx]
    have he : Cancel.A a (n+1) = Cancel.A a n + 1/↑(n+1:ℕ) := by
      unfold Cancel.A
      rw [sum_Icc_succ_top (Nat.succ_pos n),weighted_prime P.weights hp]
      have hp' : 0 < (↑(n+1:ℕ):ℝ) := by positivity
      field_simp
    rw [he] at h1
    have h3 := mul_le_mul_of_nonneg_left (P.trunc n hn).1 hx.le
    rw [show Real.log (n+1:ℕ) / ↑(n+1:ℕ) =
      Real.log (n+1:ℕ) * (1/↑(n+1:ℕ)) by ring]
    linarith only [h1,h3]
  · apply upper_offset hl H.pos hs
    rw [log_offset P.positive P.normalize _ hx]
    have h3 := mul_le_mul_of_nonneg_left (P.trunc _ hn').2 hx.le
    rw [mul_div_cancel₀ _ hx.ne'] at h3
    linarith only [h2,h3]

end EulerData
end
end Erdos708.ProductClock.Moment
