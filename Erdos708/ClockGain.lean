module
public import Erdos708.ClockTail
public import Erdos708.ClockCells

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section

theorem power_ratios {t u : ℝ} (ht : 9 ≤ t) (hu : t-1-15/1000 ≤ u) :
    t^8 ≤ 3*u^8 ∧ t^8 ≤ 8*(u-1)^8 := by
  have h1 : t ≤ 9000/7985*u := by linarith
  have h2 : t ≤ 9000/6985*(u-1) := by linarith
  have hp : 0 ≤ t := by linarith
  have h3 := pow_le_pow_left₀ hp h1 8
  have h4 := pow_le_pow_left₀ hp h2 8
  rw [mul_pow] at h3 h4
  exact ⟨h3.trans (mul_le_mul_of_nonneg_right
    (show (9000/7985 : ℝ)^8 ≤ 3 by norm_num) (by positivity)),
    h4.trans (mul_le_mul_of_nonneg_right
    (show (9000/6985 : ℝ)^8 ≤ 8 by norm_num) (by positivity))⟩

theorem scaled_correction {t : ℝ} (ht : 16/5 ≤ t) :
    t^8 * correction t = (85/1000)*(16/5)^8 := by
  have hp : 0 < t := by linarith
  rw [correction_above ht]
  field_simp

theorem correction_ratio {t : ℝ} (ht : 9 ≤ t) :
    correction (t-1-15/1000) ≤ 3*correction t := by
  let u := t-1-15/1000
  have h1 := scaled_correction (show 16/5 ≤ u by unfold u; linarith)
  have h2 := scaled_correction (show 16/5 ≤ t by linarith)
  have h3 := (power_ratios ht (show t-1-15/1000 ≤ u from le_rfl)).1
  have ht0 : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < t^8 by positivity)
  change t^8 * correction u ≤ _
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (correction_pos u).le]

theorem slope_tail {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {t u : ℝ} (ht : 9 ≤ t) (hu : t-1-15/1000 ≤ u) (i : Bool) :
    slope g f i u ≤ correction t := by
  have ht0 : 0 < t := by linarith
  have hu0 : 7 < u := by linarith
  have hz : leftEnd i ≤ u := by cases i <;> norm_num [leftEnd] <;> linarith
  have h1 := decay_tail P B (t := u) (by linarith)
  have h2 := decay_tail P B (t := u-1) (by linarith)
  obtain ⟨h3,h4⟩ := power_ratios ht hu
  have hval (v : ℝ) (k : Bool) (hv : 19/20 ≤ v) :
      level g f k v ≤ g v + f v := by
    cases k
    · exact le_add_of_nonneg_right (P.upper_pos _ hv).le
    · exact le_add_of_nonneg_left (P.lower_pos _).le
  have h5 : t^8 * level g f i u ≤ 300 := by
    have hm := mul_le_mul_of_nonneg_left (hval u i (by linarith))
      (show 0 ≤ t^8 by positivity)
    have hp := add_pos (P.lower_pos u) (P.upper_pos u (by linarith))
    linarith only [hm,h1,mul_le_mul_of_nonneg_right h3 hp.le]
  have h6 : t^8 * level g f (!i) (u-1) ≤ 800 := by
    have hm := mul_le_mul_of_nonneg_left (hval (u-1) (!i) (by linarith))
      (show 0 ≤ t^8 by positivity)
    have hp := add_pos (P.lower_pos (u-1)) (P.upper_pos (u-1) (by linarith))
    linarith only [hm,h2,mul_le_mul_of_nonneg_right h4 hp.le]
  have h7 := scaled_correction (show 16/5 ≤ t by linarith)
  rw [slope_eq hz]
  apply (div_le_iff₀ (by linarith : 0 < u)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < t^8 by positivity)
  rw [mul_add,←mul_assoc,h7]
  linarith only [hu0,h5,h6]

theorem gain {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {i : Bool} {t : ℝ} (ht : leftEnd i ≤ t) : CompactGain g f i t := by
  rcases lt_or_ge t 9 with h | h
  · exact compact_gain P B ht h
  refine ⟨correction t,(correction_pos _).le,fun _ hs _ _ ↦ slope_tail P B h hs _,?_⟩
  rw [decay_eq (show 16/5 ≤ t by linarith)]
  linarith only [correction_ratio h,correction_pos t,P.slope_pos ht]

end
end Erdos708.ProductClock
