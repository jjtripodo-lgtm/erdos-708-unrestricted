module
public import Erdos708.MomentTail
public import Erdos708.ClockGain

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {t u : ℝ}

theorem values_three (P : Delay g f) (B : GridBounds g f)
    (ht : 9 ≤ t) (hu : t-1-25/1000 ≤ u) (k : Bool) :
    t^8 * level g f k u ≤ 300 ∧ t^8 * level g f (!k) (u-1) ≤ 800 ∧
    t^8 * level g f k (u-2) ≤ 28000 := by
  obtain ⟨h1,h2,h3⟩ := ratios ht hu
  have hh (v : ℝ) (j : Bool) (L W : ℝ) (hv : 19/20 ≤ v) (hl : 0 ≤ L)
      (hp : t^8 ≤ L*v^8) (hw : (g v+f v)*v^8 < W) :
      t^8 * level g f j v ≤ L*W := by
    have hq := P.upper_pos v hv
    have he : level g f j v ≤ g v + f v := by
      cases j
      · exact le_add_of_nonneg_right hq.le
      · exact le_add_of_nonneg_left (P.lower_pos _).le
    have hd := mul_le_mul_of_nonneg_left he (show 0 ≤ t^8 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hp (add_pos (P.lower_pos v) hq).le
    linarith only [hd,hmul,mul_le_mul_of_nonneg_left hw.le hl]
  refine ⟨?_,?_,?_⟩
  · linarith only [hh u k 3 100 (by linarith) (by norm_num) h1
      (decay_tail P B (by linarith))]
  · linarith only [hh (u-1) (!k) 8 100 (by linarith) (by norm_num) h2
      (decay_tail P B (by linarith))]
  · linarith only [hh (u-2) k 28 1000 (by linarith) (by norm_num) h3
      (wide_tail P B (by linarith))]

theorem far_slope (P : Delay g f) (B : GridBounds g f)
    (ht : 9 ≤ t) (hu : t-1-25/1000 ≤ u) (k : Bool) :
    t^8 * slope g f k u ≤ 160 ∧ t^8 * slope g f (!k) (u-1) ≤ 4800 := by
  obtain ⟨h1,h2,h3⟩ := values_three P B ht hu k
  have h4 : leftEnd k ≤ u := by cases k <;> norm_num [leftEnd] <;> linarith
  have h5 : leftEnd (!k) ≤ u-1 := by cases k <;> norm_num [leftEnd] <;> linarith
  rw [slope_eq h4, slope_eq h5, Bool.not_not, show u-1-1=u-2 by ring,
    ←mul_div_assoc,←mul_div_assoc]
  constructor
  · apply (div_le_iff₀ (by linarith : 0 < u)).mpr
    linarith only [h1,h2,hu,ht]
  · apply (div_le_iff₀ (by linarith : 0 < u-1)).mpr
    linarith only [h2,h3,hu,ht]

theorem far_curve (P : Delay g f) (B : GridBounds g f)
    (ht : 9 ≤ t) (hu : t-1-25/1000 ≤ u) (k : Bool) :
    curvature g f k u ≤ 6000 / (t^8*(t+16/100)) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨h1,h2⟩ := far_slope P B ht hu k
  rw [curvature,ite_eq_right (by intro h; linarith [h.2])]
  apply (div_le_div_iff₀ (by linarith : 0 < u) (by positivity)).mpr
  have h3 := mul_le_mul_of_nonneg_right
    (show t^8 * (2*slope g f k u + slope g f (!k) (u-1)) ≤ 5120 by
      linarith only [h1,h2]) (show 0 ≤ t+16/100 by positivity)
  linarith only [h3,hu,ht]

end
end Erdos708.ProductClock.Moment
