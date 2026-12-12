module
public import Erdos708.PairCost

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}


theorem PrimeEstimates.sharp_sum (H : PrimeEstimates L B) (D : LogRules L)
    (hx : 286 ≤ x) (hle : x ≤ y) :
    harmonic y - harmonic x ≤ L (L y / L x) + (1/L x)^2 := by
  have hx1 : 1 < x := by linarith
  have hh := H.sum_hi y (hx.trans hle)
  rw [show 1/(2*(L y)^2) = (1/2)/(L y)^2 by ring] at hh
  have hu := H.reciprocal D hx1 hle (by norm_num : (0:ℝ) < 1/2) hh
  rw [show (1/2+1/2)/(L x)^2 = (1/L x)^2 by ring] at hu
  rw [D.div (D.pos _ (hx1.trans_le hle)) (D.pos _ hx1)]
  exact hu

theorem PrimeEstimates.slim (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 600 < p) (hL : 639/100 < L p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      247/100*(L (L N/(2*L p)) + (1/L p)^2) := by
  have hp1 : 1 < p := by omega
  have hp' : (286:ℝ) ≤ p := by exact_mod_cast (show 286 ≤ p by omega)
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hm := H.sharp_sum D hp' hle
  rw [hlog,show L N / 2 / L p = L N / (2*L p) by ring] at hm
  have hly := D.mono (show (0:ℝ)<p by linarith) hle
  have hpos : 0 < L N := by linarith
  have hh : 0 ≤ harmonic y - harmonic p := by
    rw [← grid_sum hle]
    exact sum_nonneg (fun _ _ ↦ by positivity)
  have h1 : 2*(1+3/L N) ≤ 247/100 := by
    have h : 3/L N ≤ 47/200 := (div_le_iff₀ hpos).mpr (by linarith)
    linarith
  exact (H.normalize D hp1 hle he).trans (mul_le_mul h1 hm hh (by norm_num))

theorem PrimeEstimates.small (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 5 ≤ p) (hu : p < 41) (hw : p^2 < N) (hw' : N ≤ p^3)
    (j : ℕ) (hj : 4*L N ≤ (j:ℝ)+1) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      2*(1+3/L N)*(∑ r ∈ (Icc (p+1) 600).filter
        (fun r : ℕ ↦ r.Prime ∧ 8*L r ≤ (j:ℝ)+1), (1:ℝ)/r) := by
  have hp1 : 1 < p := by omega
  have hp' : (1:ℝ) < p := by exact_mod_cast hp1
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hy := hp'.trans_le hle
  have hpos : 0 < L N := by linarith [D.pos y hy]
  have hu' : p^3 ≤ 40^3 := Nat.pow_le_pow_left (by omega) _
  have hN : (N:ℝ) ≤ 40^3 := by exact_mod_cast hw'.trans hu'
  have hy' : y ≤ 600 := by nlinarith
  apply (H.normalize D hp1 hle he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← grid_sum hle]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by positivity)
  intro r hr
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
  obtain ⟨hrp,hry⟩ := (mem_below (show 0 ≤ y by linarith)).mp hr
  have hgt : (p:ℝ) < r := lt_of_not_ge (fun h ↦
    hn ((mem_below (by positivity)).mpr ⟨hrp,h⟩))
  have hl : p < r := by exact_mod_cast hgt
  have hb : r ≤ 600 := by exact_mod_cast hry.trans hy'
  have hrl := D.mono (show 0 < (r:ℝ) by linarith) hry
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hb⟩,hrp,by linarith⟩

theorem no_pair_three (hw : N ≤ 3^3) : pairProducts 3 N = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨hm,r,s,hr,hs,hpr,hrs,rfl⟩ := mem_filter.mp hb
  have hr4 : r ≠ 4 := by
    intro h
    rw [h] at hr
    exact (by decide : ¬Nat.Prime 4) hr
  have hmin : 5*6 ≤ r*s := Nat.mul_le_mul (by omega) (by omega)
  have := (mem_Icc.mp hm).2
  omega


end
end Erdos708.ProductClock

