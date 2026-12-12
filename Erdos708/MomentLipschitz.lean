module
public import Erdos708.MomentData

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {s t : ℝ}

theorem abs_slope (P : Delay g f) (hs : i = true → 19/20 ≤ s) :
    0 ≤ slope g f i s ∧ slope g f i s ≤ 3 := by
  by_cases ha : leftEnd i ≤ s
  · refine ⟨(P.slope_pos ha).le, (P.slope_mono le_rfl ha).trans ?_⟩
    cases i
    · exact P.slope_top.le.trans (by norm_num)
    · rw [slope_eq (i := true) le_rfl]
      have he := P.first (19/20) le_rfl (by norm_num)
      change (f (19/20)+g (19/20-1))/(19/20) ≤ 3
      rw [he]
      norm_num
  cases i
  · change ¬ 2 ≤ s at ha
    norm_num [slope,lt_of_not_ge ha]
  · exact (ha (hs rfl)).elim

theorem level_lip (P : Delay g f) (hs : i = true → 19/20 ≤ s) (ht : s ≤ t) :
    level g f i s - level g f i t ≤ 3*(t-s) := by
  by_cases ha : leftEnd i ≤ s
  · have h1 := P.support i _ _ ha ht
    linarith only [h1,mul_le_mul_of_nonneg_left (abs_slope P hs).2 (sub_nonneg.mpr ht)]
  cases i
  · change ¬ 2 ≤ s at ha
    change g s - g t ≤ 3*(t-s)
    rw [P.cap s (le_of_not_ge ha)]
    rcases le_total t 2 with h|h
    · rw [P.cap t h]; linarith
    · have he := P.support false 2 t le_rfl h
      rw [P.slope_top] at he
      change g 2 ≤ g t + (t-2)*1 at he
      linarith
  · exact (ha (hs rfl)).elim

/-- The jump at 2 only decreases the left-minus-right slope difference.
A global one-sided estimate thus includes the switch itself. -/
theorem slope_lip (P : Delay g f) (hs : i = true → 19/20 ≤ s) (ht : s ≤ t) :
    slope g f i s - slope g f i t ≤ 10*(t-s) := by
  by_cases ha : leftEnd i ≤ s
  · have hb : (!i) = true → 19/20 ≤ s-1 := by
      cases i
      · change 2 ≤ s at ha
        intro _; linarith
      · simp
    have h1 := level_lip P hs ht
    have h2 := level_lip P hb (show s-1 ≤ t-1 by linarith)
    have h3 := mul_le_mul_of_nonneg_left (abs_slope P (fun h ↦ (hs h).trans ht)).2
      (sub_nonneg.mpr ht)
    have h4 (u : ℝ) (hu : leftEnd i ≤ u) :
        u * slope g f i u = level g f i u + level g f (!i) (u-1) := by
      rw [slope_eq hu,mul_div_cancel₀ _ ((left_pos i).trans_le hu).ne']
    have h5 : 19/20 ≤ s := by cases i <;> norm_num [leftEnd] at ha <;> linarith
    apply le_of_mul_le_mul_left _ ((left_pos i).trans_le ha)
    linarith only [h1,h2,h3,h4 s ha,h4 t (ha.trans ht),ht,
      mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr ht)]
  cases i
  · change ¬ 2 ≤ s at ha
    have he : slope g f false s = 0 := by simp [slope,lt_of_not_ge ha]
    have hp := (abs_slope (i := false) (s := t) P (by simp)).1
    linarith
  · exact (ha (hs rfl)).elim

end
end Erdos708.ProductClock.Moment
