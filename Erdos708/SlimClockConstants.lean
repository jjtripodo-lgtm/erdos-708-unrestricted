module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section


set_option warningAsError true

namespace Erdos708.ProductClock.Compact.Constants

/-- Translate the direct Mertens-product bound into the positive shift
in the normalized short-range counting variable.  Here u=1/log p and
α=(log p)/ℓ. -/
theorem shifted_parameter {u α v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 16/100) (hv : 2 ≤ v) (hv' : v ≤ 3)
    (ha : 1-u^2/2 ≤ α) :
    v+1/5*u+6*u^2 ≤ α*(v+1/5*u+8*α*u^2) := by
  have hv0 : 0 ≤ v := by linarith
  have hu2 : u^2 ≤ (16/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 16/100 by linarith)]
  have haV : (1-u^2/2)*v ≤ α*v := mul_le_mul_of_nonneg_right ha hv0
  have haU : (1-u^2/2)*u ≤ α*u := mul_le_mul_of_nonneg_right ha hu
  have hsq : 1-u^2 ≤ α^2 := by nlinarith [sq_nonneg (α-1)]
  have ha2U : (1-u^2)*u^2 ≤ α^2*u^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg u)
  have hV : u^2*v ≤ 3*u^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hv' (sq_nonneg u)]
  have hU : (1/10 : ℝ)*u + 8*u^2 ≤ 1/2 := by nlinarith
  have hMul : ((1/10 : ℝ)*u + 8*u^2)*u^2 ≤ (1/2)*u^2 :=
    mul_le_mul_of_nonneg_right hU (sq_nonneg u)
  nlinarith only [haV,haU,ha2U,hV,hMul]

/-- The small argument in the logarithm lower bound is at most 1.19. -/
theorem short_log_argument {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 100/639)
    (hv : 2 ≤ v) (hv' : v ≤ 3) :
    0 ≤ v-2+1/5*u+6*u^2 ∧ v-2+1/5*u+6*u^2 ≤ 119/100 := by
  have hn : 0 ≤ u^2 := sq_nonneg _
  have hu2 : u^2 ≤ (100/639 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 100/639 by linarith)]
  constructor <;> linarith

/-- The short-range signed lower envelope beats the semiprime upper bound.
The strict margin uses u>0 but does not need any prime-gap estimate. -/
theorem short_payment {u v : ℝ} (hu : 0 < u) (hv : 2 ≤ v) :
    (1235/1000 : ℝ)*(v-2)+(247/100)*u^2 <
      (895/1000)*((138/100)*(v-2)+9/10*(1/5*u+6*u^2)-(3/10)*u^2) := by
  nlinarith [sq_nonneg u]

theorem short_parameter_upper {u α v : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 16/100) (hv0 : 0 ≤ v) (hv : v ≤ 3)
    (ha0 : 0 ≤ α) (ha : α ≤ 1+u^2/2) :
    α*(v+1/5*u+8*α*u^2) < 33/10 := by
  have hu2 : u^2 ≤ (16/100 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ u + 16/100 by linarith)]
  have hα : α ≤ (1013/1000 : ℝ) := by linarith
  have halpha : α*u^2 ≤ (1013/1000 : ℝ)*(16/100)^2 :=
    mul_le_mul hα hu2 (sq_nonneg u) (by norm_num)
  have hp : 0 ≤ v+1/5*u+8*α*u^2 := by nlinarith [mul_nonneg ha0 (sq_nonneg u)]
  have h : v+1/5*u+8*α*u^2 ≤ (324/100 : ℝ) := by linarith
  have hf := mul_le_mul hα h hp (show 0 ≤ (1013/1000 : ℝ) by norm_num)
  linarith

theorem short_width_ratio {w c : ℝ} (hw : 1278/100 ≤ w) (hc : c ≤ 148/100) :
    (895/1000 : ℝ)*(w+c) < w := by linarith

theorem short_h_cost {t h α : ℝ}
    (ht : t ≤ 33/10) (hh0 : 0 ≤ h) (hh : h ≤ 85/1000)
    (ha0 : 0 ≤ α) (ha : α ≤ 1013/1000) :
    t*h*α^2 < 3/10 := by
  have hth : t*h ≤ (33/10 : ℝ)*(85/1000) :=
    mul_le_mul ht hh hh0 (by norm_num)
  have ha2 : α^2 ≤ (1013/1000 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ α + 1013/1000 by linarith)]
  have z := mul_le_mul hth ha2 (sq_nonneg α)
    (show 0 ≤ (33/10 : ℝ)*(85/1000) by norm_num)
  linarith



end Erdos708.ProductClock.Compact.Constants

