module
public import Erdos708.MomentOffset

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section
structure RampData (a : ℕ → ℝ) (κ γ : ℝ) (R : ℕ → ℝ) : Prop where
  start : R 600 = 0
  top : density 600/κ ≤ 5/32
  composite : ∀ n : ℕ, 600 ≤ n → n < 250000 → ¬(n+1).Prime → R (n+1) = R n
  prime : ∀ n : ℕ, 600 ≤ n → n < 250000 → (n+1).Prime →
    R (n+1) = R n + (64/1000)/↑(n+1:ℕ)
  low : ∀ n : ℕ, 600 ≤ n → n < 250000 → (n+1).Prime →
    Real.log ↑(n+1:ℕ) ≤ 1/(density n/κ)
  high : ∀ n : ℕ, 600 ≤ n → n < 250000 → (n+1).Prime →
    1/(density (n+1)/κ) ≤ Real.log ↑(n+1:ℕ) + 6/100
  anchor : 41/1000 ≤ R 250000 ∧ R 250000 ≤ 43/1000
  drift : |Signed a γ 250000| ≤ 1/1000
  energy : -262/1000 ≤ tail Real.log 250000 - Primitive a γ 250000 ∧
    tail Real.log 250000 - Primitive a γ 250000 ≤ -259/1000

namespace RampData
variable {a R : ℕ → ℝ} {κ γ : ℝ}
theorem mono (D : RampData a κ γ R) {n m : ℕ}
    (hn : 600 ≤ n) (h : n ≤ m) (hm : m ≤ 250000) : R n ≤ R m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm' ih =>
    apply le_trans (ih (by omega))
    by_cases hp : (m+1).Prime
    · rw [D.prime _ (by omega) (by omega) hp]
      exact le_add_of_nonneg_right (by positivity)
    · rw [D.composite _ (by omega) (by omega) hp]

theorem edge (D : RampData a κ γ R) (hk : 0 < κ) {n : ℕ}
    (hn : 600 ≤ n) (hp : (n+1).Prime) : Edge (density (n+1)/κ) (density n/κ) (n+1:ℕ) := by
  have h : density n/κ ≤ 5/32 := by
    clear hp
    induction n, hn using Nat.le_induction with
    | base => exact D.top
    | succ n hn ih =>
      have h : density (n+1) ≤ density n := by
        rw [density]
        split
        · exact sub_le_self _ (div_nonneg (density_pos n).le (by positivity))
        · exact le_rfl
      exact (div_le_div_of_nonneg_right h hk.le).trans ih
  refine ⟨by exact_mod_cast (show 600 < n+1 by omega),?_,div_pos (density_pos _) hk,h⟩
  rw [density,ite_eq_left hp]
  ring
end RampData
end
end Erdos708.ProductClock.Moment
