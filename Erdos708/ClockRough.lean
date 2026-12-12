module
public import Erdos708.ClockSieve
public import Erdos708.ClockCompare
public import Erdos708.RoughPayment

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Erdos708.Double.Problem
noncomputable section

theorem count_int (p N : ℕ) (z : ℤ) : count p z N = (survivors p N z).card := by
  unfold count sift survivors
  rw [Int.ceil_intCast,←Int.cast_natCast (R := ℝ) N,←Int.cast_add,Int.ceil_intCast]
  rfl

theorem error_int {κ : ℝ} (hκ : 0 < κ) (p N : ℕ) (z : ℤ) :
    error (density p) p z N = density p / κ * κ - (survivors p N z).card / (N:ℝ) := by
  unfold error
  rw [div_mul_cancel₀ _ hκ.ne',count_int]

/-- Source bounds on positive integer counts only. -/
structure Cost (p N : ℕ) (x w : ℝ) : Prop where
  short : N ≤ p^3 →
    w * ((pairProducts p N).card / (N:ℝ)) ≤ 1164/1000*(w/x-2)+2328/1000*(1/x)^2
  long : p^3 ≤ N → 63/100 ≤ w * ((largePrimes p N).card / (N:ℝ))

/-- Logarithm identities at the lengths used by the comparison. -/
structure Scale (log : ℝ → ℝ) : Prop where
  step : ∀ p : ℕ, 10000 < p → p.Prime → ∀ T : ℝ, 0 < T → log (T/p) = log T - log p
  lower : ∀ p N : ℕ, 10000 < p → p^2 < N → 2*log p ≤ log N
  middle : ∀ p N : ℕ, 10000 < p → p^2 < N → (log N ≤ 3*log p ↔ N ≤ p^3)
  upper : ∀ p N : ℕ, 10000 < p → p^2 < N → (3*log p ≤ log N ↔ p^3 ≤ N)

variable {κ : ℝ} {g f h log : ℝ → ℝ}

theorem large_cutoff (E : Estimates κ log) (S : Scale log)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ) (term : Terminal g f h κ)
    (base : SignedBound g f h (fun T ↦ log T + 4/5)
      (density 10000 / κ) (error (density 10000) 10000))
    {p N : ℕ} (hp : p.Prime) (hg : 10000 < p) (hw : p^2 < N)
    (H : Cost p N (log p) (log N)) (z : ℤ) :
    (twoLarge p N).card ≤ (survivors p N z).card := by
  have B := sieve_chain E D A init base (by
    intro r hr hr' T hT
    rw [S.step _ hr hr' _ hT]
    ring) hg.le
  have r : PrimeStep (density p/κ) (density (p-1)/κ) (log p) p := by
    cases p with
    | zero => omega
    | succ n => exact E.step (by omega) hp
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hv := S.lower _ _ hg hw
  have hl : 0 < log N := by linarith [r.logLarge]
  have he := error_int E.pos p N 1
  rw [Int.cast_one] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  refine B.compare term r hN hv rfl (error_int E.pos _ _ z) he ?_ ?_
  · intro hq
    have hc := (S.middle _ _ hg hw).mp hq
    apply le_trans _ (H.short hc)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (short_subset hc))) hN.le) hl.le
  · intro hq
    have hc := (S.upper _ _ hg hw).mp hq
    apply (H.long hc).trans
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply div_le_div_of_nonneg_right _ hN.le
    apply le_sub_iff_add_le.mpr
    rw [add_comm,←Nat.cast_add]
    exact Nat.cast_le.mpr (positive_supply p N)

end
end Erdos708.ProductClock
