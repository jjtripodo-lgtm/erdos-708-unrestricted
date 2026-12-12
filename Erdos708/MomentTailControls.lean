module
public import Erdos708.MomentFar

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section

theorem corr_ratio {t : ℝ} (ht : 9 ≤ t) :
    correction (t-1-25/1000) ≤ 3*correction t := by
  let u := t-1-25/1000
  have h1 := scaled_correction (show 16/5 ≤ u by unfold u; linarith)
  have h2 := scaled_correction (show 16/5 ≤ t by linarith)
  have h3 := (ratios ht (show t-1-25/1000 ≤ u from le_rfl)).1
  have ht0 : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < t^8 by positivity)
  change t^8 * correction u ≤ _
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (correction_pos u).le]

theorem far_controls {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    (i : Bool) {t : ℝ} (ht : 9 ≤ t) : Controls g f i t := by
  have ht0 : 0 < t := by linarith
  have h0 : 0 < t^8 := by positivity
  let M := 6000 / (t^8*(t+16/100))
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,0,hM.le,le_rfl, fun _ h _ ↦ far_curve P B ht h _, Or.inl rfl,?_⟩
  have hs : leftEnd i ≤ t := by cases i <;> norm_num [leftEnd] <;> linarith
  have hs' : leftEnd (!i) ≤ t-1 := by cases i <;> norm_num [leftEnd] <;> linarith
  have h1 := (far_slope P B ht (show t-1-25/1000 ≤ t-1 by linarith) (!i)).1
  have h2 := far_curve P B ht (show t-1-25/1000 ≤ t-1 by linarith) (!i)
  have h3 : t^8 * M ≤ 6000 := by
    have he : M * (t^8*(t+16/100)) = 6000 := div_mul_cancel₀ _ (by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left
      (show 1 ≤ t+16/100 by linarith) (mul_pos h0 hM).le]
  have h4 : t^8 * max ((t+16/100)*curvature g f (!i) (t-1) -
      3*slope g f (!i) (t-1) - 0) 0 ≤ 6000 := by
    rw [mul_max_of_nonneg _ _ h0.le]
    apply max_le
    · have h5 := (le_div_iff₀ (by positivity)).mp h2
      linarith only [h5,mul_pos h0 (P.slope_pos hs')]
    · simp
  have h5 := mul_le_mul_of_nonneg_left (corr_ratio ht) h0.le
  have h6 := scaled_correction (show 16/5 ≤ t by linarith)
  rw [decay_eq (show 16/5 ≤ t by linarith)]
  apply lt_of_mul_lt_mul_left _ h0.le
  linarith only [h1,h3,h4,h5,h6,mul_pos h0 (P.slope_pos hs)]

end
end Erdos708.ProductClock.Moment
