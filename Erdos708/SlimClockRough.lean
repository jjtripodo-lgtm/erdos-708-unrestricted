module
public import Erdos708.SlimClockSieve
public import Erdos708.SlimClockCompare
public import Erdos708.PairSlimLinear
public import Erdos708.PairCost

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Compact
open Erdos708.Double.Problem
noncomputable section
variable {κ B : ℝ} {g f h log : ℝ → ℝ}

theorem large_cutoff (E : Estimates κ log) (S : LogRules log) (H : PrimeEstimates log B)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ) (term : Terminal g f h κ)
    (base : SignedBound g f h (fun T ↦ log T + 1/5)
      (density 600 / κ) (error (density 600) 600))
    {p N : ℕ} (hp : p.Prime) (hg : 600 < p) (hw : p^2 < N)
    (z : ℤ) :
    (twoLarge p N).card ≤ (survivors p N z).card := by
  have B := sieve_chain E D A init base (by
    intro r hr hr' T hT
    rw [S.div hT (show (0:ℝ)<r by exact_mod_cast hr'.pos)]
    ring) hg.le
  have r : PrimeStep (density p/κ) (density (p-1)/κ) (log p) p := by
    cases p with
    | zero => omega
    | succ n => exact E.step (by omega) hp
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlp : (p:ℝ)^2 ≤ N := by exact_mod_cast hw.le
  have hv : 2*log p ≤ log N := by
    have hm := S.mono (by positivity) hlp
    rw [sq,S.mul hp0 hp0] at hm
    linarith
  have hl : 0 < log N := by linarith [r.logLarge]
  have he := error_int E.pos p N 1
  rw [Int.cast_one] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  refine B.compare term r hN hv rfl (error_int E.pos _ _ z) he ?_ ?_
  · intro hq
    have hc : N ≤ p^3 := by
      rw [← S.cube hp0,S.compare hN (by positivity)] at hq
      exact_mod_cast hq
    apply le_trans _ (H.slimLinear S hg r.logLarge hw)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (short_subset hc))) hN.le) hl.le
  · intro hq
    have hc : p^3 ≤ N := by
      rw [← S.cube hp0,S.compare (by positivity) hN] at hq
      exact_mod_cast hq
    apply (H.long S (by omega : 3 ≤ p) hc).trans
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply div_le_div_of_nonneg_right _ hN.le
    apply le_sub_iff_add_le.mpr
    rw [add_comm,←Nat.cast_add]
    exact Nat.cast_le.mpr (positive_supply p N)

end
end Erdos708.ProductClock.Compact
