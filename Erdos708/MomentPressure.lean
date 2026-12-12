module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment

/-- Pointwise compensation of the signed moment. The identity is written
in z=1/ℓ, D=ℓ-log p. q is the derivative of K with respect to ℓ. -/
theorem pressure {z t v m M L H h k A R K q D child G : ℝ}
    (hz : 0 < z) (hm : 0 ≤ m) (hM : 0 ≤ M) (hR : 0 ≤ R) (hk : 0 ≤ k)
    (hK : 0 ≤ K) (hK' : K ≤ 9/100) (hv : t ≤ v) (hv' : v ≤ t+16/100)
    (hD : |D| ≤ 16/100) (hq : q-D ≤ 8/100*z)
    (hchild : child ≤ G - m*(D*z) + M*(D*z)^2/2 +
      z^2*(1004/1000*H - (K-11/100000)*L))
    (hcost : 8/100*m + 128/10000*M + 1004/1000*H + 11/100000*L +
        9/100*max ((t+16/100)*R-3*m-L) 0 < 6*A - 3*h + t*k) :
    child < G + z^2*(6*A - 3*h + v*k + K*(3*m-v*R)) - z*q*m := by
  have hd : D^2 ≤ (16/100 : ℝ)^2 := by
    have hd' := mul_self_le_mul_self (abs_nonneg D) hD
    rw [←sq_abs]
    nlinarith only [hd']
  have h1 : K*(v*R-3*m-L) ≤ 9/100*max ((t+16/100)*R-3*m-L) 0 := by
    have hvm := mul_le_mul_of_nonneg_right hv' hR
    have h2 := le_max_left ((t+16/100)*R-3*m-L) 0
    have h3 := le_max_right ((t+16/100)*R-3*m-L) 0
    have h4 : v*R-3*m-L ≤ max ((t+16/100)*R-3*m-L) 0 := by linarith
    exact (mul_le_mul_of_nonneg_left h4 hK).trans (mul_le_mul_of_nonneg_right hK' h3)
  have h2 : 8/100*m + 128/10000*M + 1004/1000*H - (K-11/100000)*L <
      6*A - 3*h + v*k + K*(3*m-v*R) := by
    linarith only [hcost,h1,mul_le_mul_of_nonneg_right hv hk]
  have h3 := mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hz)
  have h4 := mul_le_mul_of_nonneg_left hq (mul_nonneg hz.le hm)
  have h5 := mul_le_mul_of_nonneg_right hd (mul_nonneg hM (sq_nonneg z))
  linarith only [hchild,h3,h4,h5]

/-- The retained negative child correction is used only in an active
child with a witnessed lower bound L. -/
theorem child_credit {b z K K0 H h m L : ℝ}
    (hz : 0 < z) (hb : z ≤ b) (hr : b^2 ≤ 1004/1000*z^2)
    (h0 : 0 ≤ K0) (hk : K - 11/100000 ≤ K0)
    (hm : L ≤ m) (hl : 0 ≤ L) (hh : 0 ≤ h) (hh' : h ≤ H) :
    b^2*(h-K0*m) ≤ z^2*(1004/1000*H - (K-11/100000)*L) := by
  have h1 := mul_le_mul hr hh' hh (by positivity)
  have h2 := mul_le_mul hk hm hl h0
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg z)
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hb 2)
    (mul_nonneg h0 (hl.trans hm))
  linarith only [h1,h3,h4]

end Erdos708.ProductClock.Moment
