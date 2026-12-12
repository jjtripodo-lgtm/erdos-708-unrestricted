module
public import Erdos708.VCore

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}


def lower (L : ℝ → ℝ) (κ x : ℝ) := L x - L κ - 1/(2*x^2)
def upper (L : ℝ → ℝ) (κ x : ℝ) := L x - L κ + 51/100/x^2

theorem sq_diff (hx : 0 < x) (hxy : x ≤ y) :
    1/x^2 - 1/y^2 ≤ (y-x)/y * (2/x^2) := by
  have hy : 0 < y := hx.trans_le hxy
  field_simp
  nlinarith [sq_nonneg (y-x)]

theorem upper_speed (D : LogRules L) (hx : 6 ≤ x) (hxy : x ≤ y) :
    97/100 * ((y-x)/y) ≤ upper L κ y - upper L κ x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hd : 2/x^2 ≤ 1/18 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hs := (sq_diff hx0 hxy).trans
    (mul_le_mul_of_nonneg_left hd (div_nonneg (sub_nonneg.mpr hxy) hy0.le))
  unfold upper
  rw [div_right_comm (51:ℝ) 100 (y^2),div_right_comm (51:ℝ) 100 (x^2),
    show 51/y^2 = 51*(1/y^2) by ring,show 51/x^2 = 51*(1/x^2) by ring]
  linarith only [hs,(contrast D hx0 hy0).1,div_nonneg (sub_nonneg.mpr hxy) hy0.le]

theorem lower_speed (D : LogRules L) (hx : 10 ≤ x) (hxy : x ≤ y) :
    lower L κ y - lower L κ x ≤ 101/100*((y-x)/x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hd : 2/x^2 ≤ 1/50 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hs := (sq_diff hx0 hxy).trans
    (mul_le_mul (div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hx0 hxy) hd
      (by positivity) (div_nonneg (sub_nonneg.mpr hxy) hx0.le))
  unfold lower
  rw [show 1/(2*y^2) = (1/y^2)/2 by ring,show 1/(2*x^2) = (1/x^2)/2 by ring]
  linarith only [hs,(contrast D hx0 hy0).2]

theorem lower_rate (D : LogRules L) (hx : 103/10 ≤ x) (hxy : x ≤ y) (ha : 30000 ≤ a)
    (h : y-x ≤ 1/a) :
    (a+1)*(lower L κ y - lower L κ x) ≤ 112/100*((a+1)/y-a/x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have ha0 : 0 < a := by linarith
  have h1 : (a+1)*(y-x) ≤ 10001/10000 := by
    apply (mul_le_mul_of_nonneg_left h (show 0 ≤ a+1 by linarith)).trans
    rw [← mul_div_assoc,div_le_iff₀ ha0]
    linarith
  have h2 : ((a+1)/y-a/x)*x ≥ 1-10001/10000/(103/10) := by
    have he : ((a+1)/y-a/x)*x = 1-(a+1)*(y-x)/y := by field_simp; ring
    rw [he]
    exact sub_le_sub le_rfl (div_le_div₀ (by norm_num) h1 (by norm_num) (hx.trans hxy))
  apply (mul_le_mul_of_nonneg_left (lower_speed (κ:=κ) D (by linarith) hxy)
    (show 0 ≤ a+1 by linarith)).trans
  apply le_of_mul_le_mul_right _ hx0
  rw [mul_assoc, mul_assoc,div_mul_cancel₀ _ hx0.ne',mul_assoc]
  linarith only [h1,h2]

theorem upper_rate (D : LogRules L) (hx : 103/10 ≤ x) (hxy : x ≤ y) (ha : 30000 ≤ a)
    (h : 1/(a+1) ≤ y-x) :
    95/100*((a+1)/y-a/x) ≤ a*(upper L κ y - upper L κ x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have ha0 : 0 < a := by linarith
  have h1 : 99/100 ≤ a*(y-x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h ha0.le)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < a+1)]
    linarith
  have h2 : (a+1)/y-a/x ≤ 1/y := by
    have := div_le_div_of_nonneg_left ha0.le hx0 hxy
    rw [add_div]
    linarith
  apply (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 95/100)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (upper_speed (κ:=κ) D (by linarith) hxy) ha0.le)
  apply le_of_mul_le_mul_right _ hy0
  rw [mul_assoc,mul_assoc,mul_assoc,div_mul_cancel₀ _ hy0.ne',div_mul_cancel₀ _ hy0.ne']
  linarith only [h1]


end
end Erdos708.ProductClock.Recip

