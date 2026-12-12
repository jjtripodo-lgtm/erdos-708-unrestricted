module
public import Erdos708.PairGrid

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}


theorem PrimeEstimates.point (H : PrimeEstimates L B) (D : LogRules L)
    (hy : 1 < y) (he : y*y = N) (hr : r ∈ below y) :
    L N / N * (below ((N:ℝ)/r)).card ≤ 2*(1+3/L N)*(1/r) := by
  have hy0 : 0 < y := by linarith
  obtain ⟨hr',hry⟩ := (mem_below hy0.le).mp hr
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr'.pos
  have hN : 0 < (N:ℝ) := he ▸ mul_pos hy0 hy0
  have hle : y ≤ (N:ℝ)/r := by
    rw [le_div_iff₀ hr0,← he]
    exact mul_le_mul_of_nonneg_left hry hy0.le
  have hlog : L N = L y + L y := by rw [←he,D.mul hy0 hy0]
  have hL : 0 < L N := by linarith [D.pos y hy]
  have hl : L N / 2 ≤ L ((N:ℝ)/r) := by linarith [D.mono hy0 hle]
  have hpos : 0 < L ((N:ℝ)/r) := by linarith
  refine (mul_le_mul_of_nonneg_left (H.pi_hi _ (hy.trans_le hle))
    (div_pos hL hN).le).trans ?_
  have h1 : (N:ℝ)/r/L ((N:ℝ)/r) ≤ (N:ℝ)/r/(L N/2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hl
  have h2 : 3/(2*L ((N:ℝ)/r)) ≤ 3/L N :=
    div_le_div_of_nonneg_left (by norm_num) hL (by linarith)
  calc
    _ ≤ L N / N * ((N:ℝ)/r/(L N/2)*(1+3/L N)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h1 (add_le_add_right h2 _) (by positivity) (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem PrimeEstimates.normalize (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 1 < p) (hle : (p:ℝ) ≤ y) (he : y*y = N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      2*(1+3/L N)*(harmonic y - harmonic p) := by
  have hy : 1 < y := lt_of_lt_of_le (by exact_mod_cast hp) hle
  have hy0 : 0 < y := by linarith
  have hN : 1 < (N:ℝ) := by nlinarith
  have hL := D.pos _ hN
  have hc := grid_le (p := p) hy0 he
  rw [← grid_sum hle,Finset.mul_sum]
  calc
    _ = L N / N * (pairProducts p N).card := by ring
    _ ≤ L N / N * (↑(∑ r ∈ below y \ below p, (below ((N:ℝ)/r)).card) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity)
    _ = ∑ r ∈ below y \ below p, L N / N * (below ((N:ℝ)/r)).card := by rw [Nat.cast_sum,Finset.mul_sum]
    _ ≤ _ := sum_le_sum (fun r hr ↦ H.point D hy he (mem_sdiff.mp hr).1)


end
end Erdos708.ProductClock

