module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section


set_option warningAsError true

namespace Erdos708.Double.ClockConstants

/-- Translate the direct Mertens-product bound into the positive shift
in the normalized short-range counting variable.  Here u=1/log p and
α=(log p)/ℓ. -/
theorem shifted_parameter {u α v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 11/100) (hv : 2 ≤ v) (hv' : v ≤ 3)
    (ha : 1-u^2/2 ≤ α) :
    v+4/5*u+6*u^2 ≤ α*(v+4/5*u+8*α*u^2) := by
  have hv0 : 0 ≤ v := by linarith
  have hu2 : u^2 ≤ (11/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 11/100 by linarith)]
  have haV : (1-u^2/2)*v ≤ α*v := mul_le_mul_of_nonneg_right ha hv0
  have haU : (1-u^2/2)*u ≤ α*u := mul_le_mul_of_nonneg_right ha hu
  have hsq : 1-u^2 ≤ α^2 := by nlinarith [sq_nonneg (α-1)]
  have ha2U : (1-u^2)*u^2 ≤ α^2*u^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg u)
  have hV : u^2*v ≤ 3*u^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hv' (sq_nonneg u)]
  have hU : (4/10 : ℝ)*u + 8*u^2 ≤ 1/2 := by nlinarith
  have hMul : ((4/10 : ℝ)*u + 8*u^2)*u^2 ≤ (1/2)*u^2 :=
    mul_le_mul_of_nonneg_right hU (sq_nonneg u)
  nlinarith only [haV,haU,ha2U,hV,hMul]

/-- The small argument in the logarithm lower bound is at most 1.16. -/
theorem short_log_argument {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 5/46)
    (hv : 2 ≤ v) (hv' : v ≤ 3) :
    0 ≤ v-2+4/5*u+6*u^2 ∧ v-2+4/5*u+6*u^2 ≤ 29/25 := by
  have hn : 0 ≤ u^2 := sq_nonneg _
  have hu2 : u^2 ≤ (5/46 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 5/46 by linarith)]
  constructor <;> linarith

/-- The short-range signed lower envelope beats the semiprime upper bound.
The strict margin uses u>0 but does not need any prime-gap estimate. -/
theorem short_payment {u v : ℝ} (hu : 0 < u) (hv : 2 ≤ v) :
    (1164/1000 : ℝ)*(v-2)+(2328/1000)*u^2 <
      (91/100)*((13/10)*(v-2+4/5*u+6*u^2)-(3/10)*u^2) := by
  nlinarith [sq_nonneg u]

/-- In the long range the prime supply after dropping the small primes
has a margin above the signed-discrepancy bound. -/
theorem long_payment {discrep loss : ℝ} (hd : discrep ≤ 63/100)
    (hl : loss ≤ 5/100) :
    discrep < 1-loss := by linarith

/-- Constants for the late-clock worst shift. -/
theorem clock_shift_cap {ell : ℝ} (he : 91/10 ≤ ell) :
    (51/100 : ℝ) < (62/10000)*ell^2 := by
  have h := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ ell + 91/10 by linarith)
  nlinarith

theorem terminal_trapezoid_slack {h a b : ℝ} (hh : 900 ≤ h)
    (ha : a ≤ (51/100)*(100*(3+8)/7))
    (hb : b ≤ 3*(1001/1000)*h) :
    a+b < 5*h := by linarith

theorem reciprocal_child_loss {u α : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 11/100) (ha : 1-u^2/2 ≤ α) :
    (1/2 : ℝ) < (51/100)*α^2 := by
  have hu2 : u^2 ≤ (11/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 11/100 by linarith)]
  nlinarith [sq_nonneg (α-1)]

theorem short_parameter_upper {u α v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 11/100) (hv0 : 0 ≤ v) (hv : v ≤ 3)
    (ha0 : 0 ≤ α) (ha : α ≤ 1+u^2/2) :
    α*(v+4/5*u+8*α*u^2) < 33/10 := by
  have hu2 : u^2 ≤ (11/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 11/100 by linarith)]
  have hα : α ≤ (101/100 : ℝ) := by linarith
  have halpha : α*u^2 ≤ (101/100 : ℝ)*(11/100)^2 :=
    mul_le_mul hα hu2 (sq_nonneg u) (by norm_num)
  have hp : 0 ≤ v+4/5*u+8*α*u^2 := by nlinarith [mul_nonneg ha0 (sq_nonneg u)]
  have h : v+4/5*u+8*α*u^2 ≤ (16/5 : ℝ) := by linarith
  have hf := mul_le_mul hα h hp (show 0 ≤ (101/100 : ℝ) by norm_num)
  linarith

theorem short_width_ratio {w c : ℝ} (hw : 92/5 ≤ w) (hc : c ≤ 17/10) :
    (91/100 : ℝ)*(w+c) < w := by linarith

theorem short_h_cost {t h α : ℝ}
    (ht : t ≤ 33/10) (hh0 : 0 ≤ h) (hh : h ≤ 85/1000)
    (ha0 : 0 ≤ α) (ha : α ≤ 101/100) :
    t*h*α^2 < 3/10 := by
  have hth : t*h ≤ (33/10 : ℝ)*(85/1000) :=
    mul_le_mul ht hh hh0 (by norm_num)
  have ha2 : α^2 ≤ (101/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ α + 101/100 by linarith)]
  have z := mul_le_mul hth ha2 (sq_nonneg α)
    (show 0 ≤ (33/10 : ℝ)*(85/1000) by norm_num)
  linarith

theorem tail_rational_bounds :
    (8/7 : ℝ)^8 < 8 ∧ (9/(9-10062/10000) : ℝ)^8 < 3 ∧
    (9/(9-20062/10000) : ℝ)^8 < 8 ∧ (85/1000 : ℝ)*(32/10)^8 > 900 := by
  norm_num


end Erdos708.Double.ClockConstants
