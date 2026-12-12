module
public import Erdos708.PairCubic
public import Erdos708.EPLong
public import Erdos708.EPPoint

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


theorem sharp (h41 : 41 ≤ p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      26/10*(L (L N/(2*L p)) + (11/100-E p)/L p) := by
  obtain ⟨y,hle,he,hlog⟩ := D.root_at (by omega : 1 < p) hw
  have h5 : 5 ≤ y := (show (5:ℝ) ≤ p by exact_mod_cast (show 5 ≤ p by omega)).trans hle
  have hh := H.reciprocal D h41 hle
  rw [hlog, show L N/2/L p = L N/(2*L p) by ring] at hh
  apply (H.normal D h5 hle he).trans
  rw [show (2:ℝ)*(13/10) = 26/10 by norm_num]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem mid (h41 : 41 ≤ p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      26/10*(L (L N/(2*L p)) + (22/100)/L p) := by
  apply (H.sharp D h41 hw).trans
  have hL := D.pos (p:ℝ) (by exact_mod_cast (show 1 < p by omega))
  have hu : 11/100-E p ≤ 22/100 := by linarith [(abs_le.mp (H.bound p h41)).1]
  gcongr

theorem cubic (h41 : 41 ≤ p) (hw : p^2 < N) (hw' : N ≤ p^3) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤ 26/10*
      ((L N/L p-2)/2-(L N/L p-2)^2/12 + (11/100-E p)/L p) := by
  apply (H.sharp D h41 hw).trans
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hL := D.pos (p:ℝ) (by exact_mod_cast (show 1 < p by omega))
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hv : 2 ≤ L N/L p := by
    have he := D.mono (show 0 < (p:ℝ)^2 by positivity)
      (show (p:ℝ)^2 ≤ N by exact_mod_cast hw.le)
    rw [sq,D.mul hp0 hp0] at he
    exact (le_div_iff₀ hL).mpr (by linarith)
  have hv' : L N/L p ≤ 3 := by
    have he := D.mono hn (show (N:ℝ) ≤ (p:ℝ)^3 by exact_mod_cast hw')
    rw [D.cube hp0] at he
    exact (div_le_iff₀ hL).mpr he
  let z := L N/L p-2
  have hz : 0 ≤ z := sub_nonneg.mpr hv
  have hz1 : z ≤ 1 := by unfold z;linarith
  have hh := D.cubic (show 0 ≤ z/2 by positivity)
  rw [show 1+z/2 = L N/(2*L p) by unfold z;ring] at hh
  have hm : L (L N/(2*L p)) ≤ z/2-z^2/12 := by
    unfold poly at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hz1 (sq_nonneg z)]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hm _) (by norm_num)

theorem small
    (hp : 5 ≤ p) (hu : p < 41) (hw : p^2 < N) (hw' : N ≤ p^3)
    (j : ℕ) (hj : 4*L N ≤ (j:ℝ)+1) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      26/10*(∑ r ∈ (Icc (p+1) 600).filter
        (fun r : ℕ ↦ r.Prime ∧ 8*L r ≤ (j:ℝ)+1), (1:ℝ)/r) := by
  have hp1 : 1 < p := by omega
  have hp' : (1:ℝ) < p := by exact_mod_cast hp1
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hu' : p^3 ≤ 40^3 := Nat.pow_le_pow_left (by omega) _
  have hN : (N:ℝ) ≤ 40^3 := by exact_mod_cast hw'.trans hu'
  have hy' : y ≤ 600 := by nlinarith
  apply (H.normal D ((show (5:ℝ) ≤ p by exact_mod_cast hp).trans hle) hle he).trans
  rw [show (2:ℝ)*(13/10) = 26/10 by norm_num]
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



end Counts

end
end Erdos708.Elementary

