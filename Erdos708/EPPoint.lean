module
public import Erdos708.VPrices
public import Erdos708.EPCounts

@[expose] public section

set_option warningAsError true
namespace Erdos708.Elementary
open Finset Erdos708.Double.Problem Erdos708.ProductClock Erdos708.ProductClock.Recip
open scoped Classical
noncomputable section

variable {p n N : ℕ} {x y : ℝ} {L : ℝ → ℝ} {E : ℕ → ℝ}

namespace Counts
variable (H : Counts L E) (D : LogRules L)
include H D


theorem prime_bound (hx : 5 ≤ x) : (below x).card * L x ≤ 13/10*x := by
  apply price_floor D hx
  exact H.upper _ ((Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith))

theorem at_point {r : ℕ} (hy : 5 ≤ y) (he : y*y = N) (hr : r ∈ below y) :
    L N / N * (below ((N:ℝ)/r)).card ≤ 2*(13/10)*(1/r) := by
  have hy0 : 0 < y := by linarith
  obtain ⟨hr',hry⟩ := (mem_below hy0.le).mp hr
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr'.pos
  have hN : 0 < (N:ℝ) := he ▸ mul_pos hy0 hy0
  have hle : y ≤ (N:ℝ)/r := by
    rw [le_div_iff₀ hr0,← he]
    exact mul_le_mul_of_nonneg_left hry hy0.le
  have hlog : L N = L y + L y := by rw [←he,D.mul hy0 hy0]
  have hl : L N ≤ 2*L ((N:ℝ)/r) := by linarith [D.mono hy0 hle]
  have hu := H.prime_bound D (hy.trans hle)
  rw [div_mul_eq_mul_div, div_le_iff₀ hN]
  have heq : 2*(13/10)*(1/r)*N = 2*((13/10)*((N:ℝ)/r)) := by ring
  rw [heq]
  linarith only [hu,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ)
    (below ((N:ℝ)/r)).card)]

theorem normal (hy : 5 ≤ y) (hle : (p:ℝ) ≤ y) (he : y*y = N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      2*(13/10)*(harmonic y - harmonic p) := by
  have hy0 : 0 < y := by linarith
  have hN : 1 < (N:ℝ) := by nlinarith
  have hL := D.pos _ hN
  have hc := grid_le (p := p) hy0 he
  rw [← grid_sum hle,Finset.mul_sum]
  calc
    _ = L N / N * (pairProducts p N).card := by ring
    _ ≤ L N / N * (↑(∑ r ∈ below y \ below p, (below ((N:ℝ)/r)).card) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity)
    _ = ∑ r ∈ below y \ below p, L N / N * (below ((N:ℝ)/r)).card :=
      by rw [Nat.cast_sum,Finset.mul_sum]
    _ ≤ _ := sum_le_sum (fun _ hr ↦ H.at_point D hy he (mem_sdiff.mp hr).1)



end Counts

end
end Erdos708.Elementary

