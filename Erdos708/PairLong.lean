module
public import Erdos708.PairGrid

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}


theorem lost_primes (p N : ℕ) : (below N).card ≤ (largePrimes p N).card + p := by
  have hs : below N ⊆ largePrimes p N ∪ Icc 1 p := by
    intro q hq
    obtain ⟨hp,hm⟩ := (mem_below (by positivity)).mp hq
    have hN : q ≤ N := by exact_mod_cast hm
    rcases le_or_gt q p with h|h
    · exact mem_union_right _ (mem_Icc.mpr ⟨hp.pos,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hN⟩,hp,h⟩)
  exact (card_le_card hs).trans (by simpa [Nat.card_Icc] using card_union_le (largePrimes p N) (Icc 1 p))

theorem LogRules.long_loss (D : LogRules L) (hx : 3 ≤ x) (hy : x^3 ≤ y) :
    L y * x ≤ 37/100*y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hlog : L (x^3) = 3 * L x := by
    rw [pow_succ,sq,D.mul (by positivity) hx0,D.mul hx0 hx0]; ring
  have hbase : 3 * L x ≤ 37/100*x^2 := by
    have h := D.tangent (x := 3) (by norm_num) hx0
    nlinarith [D.three,sq_nonneg (x-3)]
  have h := D.tangent (show 0 < x^3 by positivity) hy0
  have hdiff : (y/x^3-1)*x ≤ 37/100*(y-x^3) := by
    have hx2 : 1 ≤ 37/100*x^2 := by nlinarith
    calc
      _ = (y-x^3)/x^2 := by field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity : 0 < x^2)]
        nlinarith [mul_le_mul_of_nonneg_left hx2 (sub_nonneg.mpr hy)]
  nlinarith [mul_le_mul_of_nonneg_right (show L y ≤ 37/100*x^2+(y/x^3-1) by
    linarith) hx0.le]

theorem PrimeEstimates.long (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 3 ≤ p) (hw : p^3 ≤ N) :
    63/100 ≤ L N * ((largePrimes p N).card/(N:ℝ)) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hw' : (p:ℝ)^3 ≤ N := by exact_mod_cast hw
  have hN : (17:ℝ) ≤ N := by
    have hc : (3:ℝ)^3 ≤ (p:ℝ)^3 := by gcongr
    linarith
  have hL := D.pos (N:ℝ) (by linarith)
  have h0 : 0 < (N:ℝ) := by linarith
  have hpi := (div_le_iff₀ hL).mp (H.pi_lo _ hN)
  have hl := D.long_loss hp' hw'
  have hc : ((below N).card:ℝ) ≤ (largePrimes p N).card + (p:ℝ) := by
    exact_mod_cast lost_primes p N
  rw [← mul_div_assoc,le_div_iff₀ h0]
  nlinarith [mul_le_mul_of_nonneg_right hc hL.le]


end
end Erdos708.ProductClock

