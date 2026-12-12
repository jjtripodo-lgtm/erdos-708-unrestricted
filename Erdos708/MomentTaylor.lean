module
public import Erdos708.MomentData

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section

theorem weak_descent {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (left : ∀ x ∈ Icc a b, ∃ M : ℝ, 0 < M ∧
      ∀ y ∈ Icc a x, F x ≤ F y + (x-y)*M)
    (right : ∀ x ∈ Ico a b, ∀ ε : ℝ, 0 < ε → ∃ y ∈ Ioc x b, F y ≤ F x + (y-x)*ε) :
    F b ≤ F a := by
  rcases hab.eq_or_lt with h|h
  · exact h ▸ le_rfl
  by_contra! hf
  let ε := (F b-F a)/(2*(b-a))
  have hp : 0 < ε := div_pos (sub_pos.mpr hf) (by linarith)
  have hq : (F b-F a) = ε*(2*(b-a)) := (div_mul_cancel₀ _ (by linarith : 2*(b-a) ≠ 0)).symm
  have hd : (F b - b*ε) ≤ (F a - a*ε) := by
    apply descent (F:=fun t => F t - t*ε) hab
    · intro x hx
      obtain ⟨m,hm,hm'⟩ := left x hx
      refine ⟨m,hm,?_⟩
      intro y hy
      linarith [hm' y hy, mul_le_mul_of_nonneg_right hy.2 hp.le]
    · intro x hx
      obtain ⟨y,hy,hy'⟩ := right x hx ε hp
      exact ⟨y,hy,by linarith⟩
  linarith

theorem quad_descent {F : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hm : 0 ≤ M)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → F y - F x ≤ M*(y-x)^2) : F b ≤ F a := by
  apply weak_descent hab
  · intro x hx
    refine ⟨M*(b-a)+1, by linarith [mul_nonneg hm (sub_nonneg.mpr hab)],?_⟩
    intro y hy
    have hs : x-y ≤ b-a := by linarith [hx.2,hy.1]
    linarith [h y x hy.1 hy.2 hx.2, hy.2,
      mul_le_mul_of_nonneg_left hs (mul_nonneg hm (sub_nonneg.mpr hy.2))]
  · intro x hx ε hε
    let y := min b (x+ε/(M+1))
    have hy : x < y := lt_min hx.2 (lt_add_of_pos_right _ (by positivity))
    have hb : y ≤ b := min_le_left _ _
    have hd : y-x ≤ ε/(M+1) := sub_le_iff_le_add'.mpr (min_le_right _ _)
    have hl := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < M+1)).mp hd)
      (sub_nonneg.mpr hy.le)
    exact ⟨y,⟨hy,hb⟩,by linarith [h x y hx.1 hy.le hb, sq_nonneg (y-x)]⟩

variable {g f : ℝ → ℝ} (P : Delay g f) {i : Bool}
include P

theorem reverse_tangent {x y : ℝ} (hx : leftEnd i ≤ x) (hy : x ≤ y) :
    (y-x)*slope g f i y ≤ level g f i x - level g f i y := by
  have hp := P.slope_pos (hx.trans hy)
  have hd : level g f i y + y*slope g f i y ≤ level g f i x + x*slope g f i y := by
    apply weak_descent (F:=fun t => level g f i t + t*slope g f i y) hy
    · intro a ha
      refine ⟨_,hp, fun b hb => ?_⟩
      linarith [P.mono (hx.trans hb.1) hb.2]
    · intro a ha ε hε
      obtain ⟨δ,hδ,hδ'⟩ := P.right i a (hx.trans ha.1) ε hε
      let b := min y (a+δ/2)
      have hb : a < b := lt_min ha.2 (by linarith)
      have hu : b < a+δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨b,⟨hb,min_le_left _ _⟩,?_⟩
      linarith [hδ' b ⟨hb,hu⟩,mul_le_mul_of_nonneg_left
        (P.slope_mono (hx.trans ha.1) ha.2.le) (sub_nonneg.mpr hb.le)]
  linarith

theorem curvature_local {x y M : ℝ} (hx : leftEnd i ≤ x) (hy : x ≤ y)
    (hm : curvature g f i x ≤ M)
    (hcell : leftEnd (!i) ≤ x-1 ∨ (i=true ∧ y ≤ 3)) :
    slope g f i x - slope g f i y ≤ M*(y-x) := by
  have hd : level g f (!i) (x-1) ≤ level g f (!i) (y-1) + (y-x)*slope g f (!i) (x-1) := by
    rcases hcell with h|⟨h,h3⟩
    · simpa only [sub_sub_sub_cancel_right] using
        P.support (!i) (x-1) (y-1) h (by linarith)
    subst i
    change g (x-1) ≤ g (y-1)+(y-x)*slope g f false (x-1)
    rw [P.cap _ (by linarith),P.cap (y-1) (by linarith)]
    rcases lt_or_eq_of_le (show x-1 ≤ 2 by linarith) with h|h
    · simp [slope,h]
    · rw [h,P.slope_top]
      linarith
  have hp := (left_pos i).trans_le hx
  have h1 : x*slope g f i x = level g f i x + level g f (!i) (x-1) := by
    rw [slope_eq hx, mul_div_cancel₀ _ hp.ne']
  have h2 : y*slope g f i y = level g f i y + level g f (!i) (y-1) := by
    rw [slope_eq (hx.trans hy),mul_div_cancel₀ _ (hp.trans_le hy).ne']
  have hn : ¬((!i) = true ∧ x < 2) := by
    cases i
    · change 2 ≤ x at hx
      simp [not_lt.mpr hx]
    · simp
  rw [curvature, ite_eq_right hn, div_le_iff₀ hp] at hm
  apply le_of_mul_le_mul_left _ hp
  linarith [P.support i x y hx hy, mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_left (P.slope_mono hx hy) (sub_nonneg.mpr hy)]

theorem curvature_band {x y M : ℝ} (hx : leftEnd i ≤ x) (hy : x ≤ y)
    (hm : ∀ t, x ≤ t → t ≤ y → curvature g f i t ≤ M) :
    slope g f i x - slope g f i y ≤ M*(y-x) := by
  cases i
  · change 2 ≤ x at hx
    exact curvature_local P hx hy (hm x le_rfl hy)
      (.inl (by change 19/20 ≤ x-1; linarith))
  · rcases le_total y 3 with h|h
    · exact curvature_local P hx hy (hm x le_rfl hy) (.inr ⟨rfl,h⟩)
    rcases le_total 3 x with h'|h'
    · exact curvature_local P hx hy (hm x le_rfl hy)
        (.inl (by change 2 ≤ x-1; linarith))
    have h1 := curvature_local P hx h' (hm x le_rfl hy) (.inr ⟨rfl,le_rfl⟩)
    have h2 := curvature_local P (hx.trans h') h (hm 3 h' h)
      (.inl (by change (2:ℝ) ≤ 3-1; norm_num))
    linarith


theorem forward {r t M : ℝ} (hr : leftEnd i ≤ r) (ht : r ≤ t) (hm : 0 ≤ M)
    (hc : ∀ u, r ≤ u → u ≤ t → curvature g f i u ≤ M) :
    level g f i t ≤ level g f i r - slope g f i r * (t-r) + M*(t-r)^2/2 := by
  let F := fun x => level g f i x + slope g f i r * (x-r) - M*(x-r)^2/2
  have h : F t ≤ F r := by
    apply quad_descent ht hm
    intro x y hx hxy hy
    have hs := reverse_tangent P (hr.trans hx) hxy
    have hl := curvature_band P hr (hx.trans hxy)
      (fun u hu hu' => hc u hu (hu'.trans hy))
    unfold F
    linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hxy),
      mul_nonneg hm (sq_nonneg (y-x))]
  unfold F at h
  linarith

theorem backward {r t M : ℝ} (ht : leftEnd i ≤ t) (hr : t ≤ r) (hm : 0 ≤ M)
    (hc : ∀ u, t ≤ u → u ≤ r → curvature g f i u ≤ M) :
    level g f i t ≤ level g f i r - slope g f i r * (t-r) + M*(t-r)^2/2 := by
  let F := fun x => -level g f i x - slope g f i r * (x-r) + M*(x-r)^2/2
  have h : F r ≤ F t := by
    apply quad_descent hr hm
    intro x y hx hxy hy
    have hs := P.support i x y (ht.trans hx) hxy
    have hl := curvature_band P (ht.trans hx) (hxy.trans hy)
      (fun u hu hu' => hc u (hx.trans hu) hu')
    unfold F
    linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hxy),
      mul_nonneg hm (sq_nonneg (y-x))]
  unfold F at h
  linarith

theorem taylor {r e M : ℝ} (hr : i = true → 975/1000 ≤ r) (he : |e| ≤ 25/1000)
    (hm : 0 ≤ M) (hc : ∀ u : ℝ, r - 25/1000 ≤ u → u ≤ r + 25/1000 →
      curvature g f i u ≤ M) :
    level g f i (r+e) ≤ level g f i r - slope g f i r * e + M * e^2 / 2 := by
  rw [abs_le] at he
  by_cases h : leftEnd i ≤ r
  · rcases le_total r (r+e) with hp|hp
    · have ha := forward P h hp hm (fun u hu hu' => hc u (by linarith) (by linarith))
      rwa [show r+e-r=e by ring] at ha
    rcases le_total (leftEnd i) (r+e) with hl|hl
    · have ha := backward P hl hp hm (fun u hu hu' => hc u (by linarith) (by linarith))
      rwa [show r+e-r=e by ring] at ha
    cases i
    · change r+e ≤ 2 at hl
      change 2 ≤ r at h
      have ha := backward P (i:=false) (t:=2) le_rfl h hm
        (fun u hu hu' => hc u (by linarith) (by linarith))
      have hs := P.slope_pos (i:=false) (t:=r) h
      have hsq : (2-r)^2 ≤ e^2 := by
        linarith [mul_nonneg (by linarith : 0 ≤ 2-r-e) (by linarith : 0 ≤ r-2-e)]
      change g 2 ≤ g r - _ + _ at ha
      change g (r+e) ≤ g r - _ + _
      rw [P.cap _ hl]
      linarith [mul_le_mul_of_nonneg_left (by linarith : e ≤ 2-r) hs.le,
        mul_le_mul_of_nonneg_left hsq hm]
    · change r+e ≤ 19/20 at hl
      have hs := hr rfl
      have heq : r+e = 19/20 := by linarith
      have ha := backward P (i:=true) (t:=r+e) (by exact heq.ge) hp hm
        (fun u hu hu' => hc u (by linarith) (by linarith))
      rwa [show r+e-r=e by ring] at ha
  cases i
  · change ¬ (2 ≤ r) at h
    change g (r+e) ≤ g r - slope g f false r * e + M*e^2/2
    have hs : slope g f false r = 0 := by simp [slope,not_le.mp h]
    rw [hs,P.cap r (by linarith)]
    have hle : g (r+e) ≤ g 2 := by
      rcases le_total (r+e) 2 with hu|hu
      · exact (P.cap _ hu).le
      exact P.lower_mono 2 _ hu
    linarith [mul_nonneg hm (sq_nonneg e)]
  · change ¬ (19/20 ≤ r) at h
    linarith [hr rfl]

end
end Erdos708.ProductClock.Moment
