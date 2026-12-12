module
public import Erdos708.PairSlim

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}

theorem PrimeEstimates.slimLinear (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 600 < p) (hL : 639/100 < L p) (hw : p^2 < N) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤
      1235/1000*(L N/L p - 2) + 247/100*(1/L p)^2 := by
  have hp1 : 1 < p := by omega
  obtain ⟨y,hle,he,hlog⟩ := D.root_at hp1 hw
  have hx : 0 < L p := by linarith
  have hy := D.mono (show 0 < (p:ℝ) by exact_mod_cast (show 0 < p by omega)) hle
  have hn : 0 < L N := by linarith
  have hu := D.tangent hx (show 0 < L N / 2 by positivity)
  rw [← D.div (show 0 < L N / 2 by positivity) hx,
    show L N / 2 / L p = L N / (2*L p) by ring] at hu
  refine (H.slim D hp hL hw).trans ?_
  have h := mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 247/100)
  rw [show L N / (2*L p) = L N/L p/2 by ring] at h
  rw [show L N / (2*L p) = L N/L p/2 by ring]
  linarith only [h]


end
end Erdos708.ProductClock

