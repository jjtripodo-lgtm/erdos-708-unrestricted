module
public import Erdos708.EPCounts

@[expose] public section

set_option warningAsError true
namespace Erdos708.Elementary
open Finset Erdos708.Double.Problem Erdos708.ProductClock Erdos708.ProductClock.Recip
open scoped Classical
noncomputable section

variable {p n N : ℕ} {x y : ℝ} {L : ℝ → ℝ} {E : ℕ → ℝ}


theorem lost (hp : 3 ≤ p) (N : ℕ) : pc N ≤ (largePrimes p N).card + ((p:ℝ)-1) := by
  have hs : below N ⊆ largePrimes p N ∪ Icc 2 p := by
    intro q hq
    obtain ⟨hq,hm⟩ := (mem_below (by positivity)).mp hq
    have hN : q ≤ N := by exact_mod_cast hm
    rcases le_or_gt q p with h|h
    · exact mem_union_right _ (mem_Icc.mpr ⟨hq.two_le,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,hN⟩,hq,h⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Icc,show p+1-2=p-1 by omega] at hc
  have h := Nat.cast_le (α:=ℝ) |>.mpr hc
  rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at h
  exact h

theorem loss (D : LogRules L) (hx : 3 ≤ x) (hy : x^3 ≤ y) :
    L y * (x-1) ≤ 27/100*y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hm : 0 ≤ x-1 := by linarith
  have h1 := D.tangent (x:=3) (by norm_num) hx0
  have hbase : 3*L x*(x-1) ≤ 27/100*x^3 := by
    have h : 3*L x ≤ x + 3/10 := by linarith [D.three]
    linarith only [mul_le_mul_of_nonneg_right h hm,sq_nonneg (x-3),
      pow_nonneg (sub_nonneg.mpr hx) 3,hx]
  have h := D.tangent (show 0 < x^3 by positivity) hy0
  rw [D.cube hx0] at h
  have hdiff : (y/x^3-1)*(x-1) ≤ 27/100*(y-x^3) := by
    have hx2 : 1 ≤ 27/100*x^2 := by nlinarith
    calc
      _ ≤ (y/x^3-1)*x := mul_le_mul_of_nonneg_left (by linarith)
        (sub_nonneg.mpr ((one_le_div (by positivity)).mpr hy))
      _ = (y-x^3)/x^2 := by field_simp
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity : 0 < x^2)]
        nlinarith [mul_le_mul_of_nonneg_left hx2 (sub_nonneg.mpr hy)]
  linarith only [hbase,hdiff,mul_le_mul_of_nonneg_right h hm]

theorem Counts.long (H : Counts L E) (D : LogRules L) (hp : 3 ≤ p) (hw : p^3 ≤ N) :
    63/100 ≤ L N * ((largePrimes p N).card/(N:ℝ)) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hw' : (p:ℝ)^3 ≤ N := by exact_mod_cast hw
  have hN : (27:ℝ) ≤ N := by
    have hc : (3:ℝ)^3 ≤ (p:ℝ)^3 := by gcongr
    linarith
  have hL := D.pos (N:ℝ) (by linarith)
  have h0 : 0 < (N:ℝ) := by linarith
  rw [← mul_div_assoc,le_div_iff₀ h0]
  have hh := mul_le_mul_of_nonneg_right (lost hp N) hL.le
  have hpi := H.lower N (by exact_mod_cast hN)
  linarith only [hpi,loss D hp' hw',hh]


end
end Erdos708.Elementary

