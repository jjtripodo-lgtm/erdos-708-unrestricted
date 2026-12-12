module
public import Erdos708.PairNormalize
public import Erdos708.PairHarmonic

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}


theorem PrimeEstimates.mid (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 41 ≤ p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      2*(1+3/L N)*(L (L N/(2*L p)) + (3/2)/(L p)^2) := by
  have hp1 : 1 < p := by omega
  have hp' : (1:ℝ) < p := by exact_mod_cast hp1
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hm := H.mid_sum D hp' hle
  rw [hlog,show L N / 2 / L p = L N / (2*L p) by ring] at hm
  have hpos : 0 < L N := by linarith [D.pos y (hp'.trans_le hle)]
  exact (H.normalize D hp1 hle he).trans (mul_le_mul_of_nonneg_left hm (by positivity))

theorem short_constant (hx : 92/10 < x) (hw : 2*x ≤ w) :
    2*(1+3/w)*(w/2/x - 1 + (1/x)^2) ≤ 1164/1000*(w/x-2)+2328/1000*(1/x)^2 := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < w := by linarith
  have h1 : 2*(1+3/w) ≤ 2328/1000 := by
    have h : 3/w ≤ 164/1000 := (div_le_iff₀ hw0).mpr (by linarith)
    linarith
  have h2 : 0 ≤ w/2/x-1+(1/x)^2 := by
    have h : 1 ≤ w/2/x := (le_div_iff₀ hx0).mpr (by linarith)
    linarith [sq_nonneg (1/x)]
  refine (mul_le_mul_of_nonneg_right h1 h2).trans ?_
  exact le_of_eq (by ring)

theorem PrimeEstimates.short (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 10000 < p) (hL : 92/10 < L p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      1164/1000*(L N/L p-2)+2328/1000*(1/L p)^2 := by
  have hp1 : 1 < p := by omega
  have hp' : (286:ℝ) ≤ p := by exact_mod_cast (show 286 ≤ p by omega)
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hm := H.large_sum D hp' hle
  have hly := D.mono (show (0:ℝ)<p by linarith) hle
  have hw' : 2*L p ≤ L N := by linarith
  have hpos : 0 < L N := by linarith
  rw [hlog] at hm
  exact (H.normalize D hp1 hle he).trans ((mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*(1+3/L N) by positivity)).trans (short_constant hL hw'))


end
end Erdos708.ProductClock

