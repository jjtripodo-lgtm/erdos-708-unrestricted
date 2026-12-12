module
public import Erdos708.PairGrid

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}


theorem LogRules.root_at (D : LogRules L) (hp : 1 < p) (hw : p^2 < N) :
    ∃ y : ℝ, (p:ℝ) ≤ y ∧ y*y = N ∧ L y = L N / 2 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨y,hy,he⟩ := D.root _ hn
  have hpn : (p:ℝ)^2 < N := by exact_mod_cast hw
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  refine ⟨y,?_,he,?_⟩
  · nlinarith
  rw [← he,D.mul hy hy]
  ring

theorem PrimeEstimates.reciprocal (H : PrimeEstimates L B) (D : LogRules L)
    (hx : 1 < x) (hle : x ≤ y) {a : ℝ} (ha : 0 < a)
    (hh : harmonic y ≤ L (L y) + B + a / (L y)^2) :
    harmonic y - harmonic x ≤ L (L y) - L (L x) + (a+1/2)/(L x)^2 := by
  have hx' := D.pos _ hx
  have hl := D.mono (show 0 < x by linarith) hle
  have hs : (L x)^2 ≤ (L y)^2 := by gcongr
  have hu := div_le_div_of_nonneg_left ha.le (show 0 < (L x)^2 by positivity) hs
  have he : (a+1/2)/(L x)^2 = a/(L x)^2 + 1/(2*(L x)^2) := by ring
  linarith only [he,hu,hh,H.sum_lo _ hx]

theorem PrimeEstimates.mid_sum (H : PrimeEstimates L B) (D : LogRules L)
    (hx : 1 < x) (hle : x ≤ y) :
    harmonic y - harmonic x ≤ L (L y / L x) + (3/2)/(L x)^2 := by
  have hx' := D.pos _ hx
  have hy := D.pos _ (hx.trans_le hle)
  have he : L (L y / L x) + L (L x) = L (L y) := by
    rw [← D.mul (div_pos hy hx') hx',div_mul_cancel₀ _ hx'.ne']
  have hh := H.reciprocal D hx hle (by norm_num : (0:ℝ) < 1) (H.sum_mid y (hx.trans_le hle))
  rw [show (1:ℝ)+1/2=3/2 by norm_num] at hh
  linarith only [he,hh]

theorem PrimeEstimates.large_sum (H : PrimeEstimates L B) (D : LogRules L)
    (hx : 286 ≤ x) (hle : x ≤ y) :
    harmonic y - harmonic x ≤ L y / L x - 1 + (1/L x)^2 := by
  have hx1 : 1 < x := by linarith
  have hh := H.sum_hi y (hx.trans hle)
  rw [show 1/(2*(L y)^2) = (1/2)/(L y)^2 by ring] at hh
  have hu := H.reciprocal D hx1 hle (by norm_num : (0:ℝ) < 1/2) hh
  rw [show (1/2+1/2)/(L x)^2 = (1/L x)^2 by ring] at hu
  exact hu.trans (add_le_add_left (D.tangent (D.pos _ hx1) (D.pos _ (hx1.trans_le hle))) _)


end
end Erdos708.ProductClock

