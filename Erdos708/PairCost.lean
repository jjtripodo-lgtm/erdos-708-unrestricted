module
public import Erdos708.PairShort
public import Erdos708.PairLong
public import Erdos708.ClockRough

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}


theorem PrimeEstimates.cost (H : PrimeEstimates L B) (D : LogRules L)
    (hp : 10000 < p) (hL : 92/10 < L p) (hw : p^2 < N) :
    Cost p N (L p) (L N) :=
  ⟨fun _ ↦ H.short D hp hL hw,H.long D (by omega)⟩

theorem LogRules.div (D : LogRules L) (hx : 0 < x) (hy : 0 < y) :
    L (x/y) = L x - L y := by
  rw [eq_sub_iff_add_eq,← D.mul (div_pos hx hy) hy,div_mul_cancel₀ _ hy.ne']

theorem LogRules.compare (D : LogRules L) (hx : 0 < x) (hy : 0 < y) :
    L x ≤ L y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, D.mono hx⟩
  by_contra! hn
  have h1 := D.pos _ ((one_lt_div hy).mpr hn)
  rw [D.div hx hy] at h1
  exact not_lt_of_ge h (sub_pos.mp h1)

theorem LogRules.cube (D : LogRules L) (hx : 0 < x) : L (x^3) = 3*L x := by
  rw [pow_succ,sq,D.mul (by positivity) hx,D.mul hx hx]
  ring

theorem LogRules.scale (D : LogRules L) : Scale L := by
  constructor
  · intro p _ hp T ht
    exact D.div ht (by exact_mod_cast hp.pos)
  · intro p N hp hw
    have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hl : (p:ℝ)^2 ≤ N := by exact_mod_cast hw.le
    have hm := D.mono (show 0 < (p:ℝ)^2 by positivity) hl
    rw [sq,D.mul hp0 hp0] at hm
    linarith
  · intro p N hp hw
    have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [← D.cube hp0,D.compare hn0 (by positivity)]
    norm_cast
  intro p N hp hw
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [← D.cube hp0,D.compare (by positivity) hn0]
  norm_cast


end
end Erdos708.ProductClock

