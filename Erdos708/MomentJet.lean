module
public import Erdos708.ClockJet
public import Erdos708.MomentData

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section

variable {g f : ℝ → ℝ} {t : ℝ} {i : Bool}

theorem level_jet (P : Delay g f) (ht : i = true → 19/20 ≤ t) :
    Jet (level g f i) t (-slope g f i t) := by
  by_cases ha : leftEnd i ≤ t
  · intro ε hε
    obtain ⟨δ,hδ,hg⟩ := P.right i t ha ε hε
    refine ⟨δ,hδ,fun y hy ↦ ?_⟩
    have hd := sub_pos.mpr hy.1
    have h1 := P.support i _ _ ha hy.1.le
    have h2 := hg y hy
    unfold rate
    apply abs_le.mpr
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hd]
      linarith only [h1,mul_pos hε hd]
    · rw [sub_le_iff_le_add,div_le_iff₀ hd]
      linarith only [h2]
  cases i
  · change ¬ 2 ≤ t at ha
    have h0 := lt_of_not_ge ha
    have hz : slope g f false t = 0 := by simp [slope,h0]
    rw [hz,neg_zero]
    exact (Jet.constant t (g 2)).local_eq h0 (fun _ hy ↦ P.cap _ hy.2.le)
  · exact (ha (ht rfl)).elim

theorem slope_jet (P : Delay g f) (ht : i = true → 19/20 ≤ t) :
    Jet (slope g f i) t (-curvature g f i t) := by
  by_cases ha : leftEnd i ≤ t
  · have ht0 := (left_pos i).trans_le ha
    have hh : (!i) = true → 19/20 ≤ t-1 := by
      cases i
      · change 2 ≤ t at ha
        intro _; linarith
      · simp
    have hj := level_jet (i := !i) P hh
    have hs : Jet (fun y ↦ y-1) t (1-0) :=
      (Jet.identity t).sub (Jet.constant _ 1)
    have hq := Jet.comp (G := fun y ↦ y-1) (x := t) hj hs (fun y hy ↦ by linarith)
    have hp := ((level_jet (i := i) P ht).add hq).mul (Jet.reciprocal ht0)
    have he : curvature g f i t = (2*slope g f i t + slope g f (!i) (t-1))/t := by
      cases i
      · change 2 ≤ t at ha
        simp [curvature,not_lt_of_ge ha]
      · simp [curvature]
    have hv : Jet (fun y ↦ (level g f i y + level g f (!i) (y-1))*(1/y)) t
        (-curvature g f i t) := by
      convert hp using 1
      rw [he,slope_eq ha]
      ring
    refine hv.congr (fun y hy ↦ ?_)
    rw [slope_eq (ha.trans hy)]
    ring
  cases i
  · change ¬ 2 ≤ t at ha
    have h0 := lt_of_not_ge ha
    have hz : curvature g f false t = 0 := by simp [curvature,h0]
    rw [hz,neg_zero]
    exact (Jet.constant t 0).local_eq h0 (fun _ hy ↦ by simp [slope,hy.2])
  · exact (ha (ht rfl)).elim

theorem correction_jet (t : ℝ) : Jet correction t (-decay t) := by
  by_cases ht : t < 16/5
  · rw [decay,ite_eq_left ht,neg_zero]
    exact (Jet.constant t (85/1000)).local_eq ht (fun _ hy ↦ correction_at hy.2.le)
  have h1 := le_of_not_gt ht
  have ht0 : 0 < t := by linarith
  have d1 := (Jet.constant t (16/5)).mul (Jet.reciprocal ht0)
  have d2 := d1.mul d1
  have d4 := d2.mul d2
  have d8 := d4.mul d4
  have d := (Jet.constant t (85/1000)).mul d8
  have h2 : -decay t = -(8 * (85/1000 * ((16/5)/t)^8) / t) := by
    rw [decay,ite_eq_right ht,correction_above h1]
  rw [h2]
  convert d.congr (G := correction) (fun y hy ↦ ?_) using 1
  · ring
  · rw [correction_above (h1.trans hy)]
    ring

end
end Erdos708.ProductClock.Moment
