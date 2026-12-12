module
public import Erdos708.MomentDerivative
public import Erdos708.MomentOpposite

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section

/-- Arithmetic inputs local to one clock step. The moment is affine in
1/z with slope q; the requested range includes both endpoints. -/
structure Step (K q a b p x : ℝ) : Prop where
  order : a ≤ b
  args : ∀ z ∈ Icc a b, ClockArgs a b p x z
  range : ∀ z ∈ Icc a b, 0 ≤ line K q b z ∧ line K q b z ≤ 9/100
  shift : ∀ z ∈ Icc a b, line K q b z - 11/100000 ≤ K
  drift : ∀ z ∈ Icc a b, q-(1/z-x) ≤ 8/100*z

theorem curve_nonneg {g f : ℝ → ℝ} (P : Delay g f) {i : Bool} {t : ℝ}
    (ht : i = true → 19/20 ≤ t) : 0 ≤ curvature g f i t := by
  unfold curvature
  split
  · exact le_rfl
  · rename_i h
    have ha : leftEnd i ≤ t := by
      cases i
      · change 2 ≤ t
        exact le_of_not_gt (fun h1 ↦ h ⟨rfl,h1⟩)
      · exact ht rfl
    have h1 := P.slope_pos ha
    have h2 := (abs_slope P (opp_domain ha)).1
    have h3 := (left_pos i).trans_le ha
    positivity

namespace Step
variable {K q a b p x w z : ℝ} {g f : ℝ → ℝ} {i : Bool}

theorem initial (H : Step K q a b p x) : 0 ≤ K := by
  simpa [line] using (H.range b ⟨H.order,le_rfl⟩).1

theorem increase (H : Step K q a b p x) (P : Delay g f)
    (hz : z ∈ Icc a b) (ht : leftEnd i ≤ phase w z) (U : Controls g f i (phase w z)) :
    slot g f (!i) K (w-x) b / b < gain g f i (line K q b z) q w z := by
  obtain ⟨M,L,hM,hL,hm,hl,hc⟩ := U
  have C := H.args _ hz
  have ha : 19/20 ≤ phase w z := (show 19/20 ≤ leftEnd i by
    cases i <;> norm_num [leftEnd]).trans ht
  have B : ChildBounds (phase w z) (phase (w-x) b) x z b := C.compare w ha
  have h1 := child_term (i := i) P B C.pos hz.2 (H.shift _ hz) H.initial hL hl
  have h2 := child_profile P B C.pos ht hM hm
  have h3 := h1.trans (add_le_add_left h2 _)
  have hr := opp_domain ht
  have h6 := decay_nonneg (phase w z)
  have hv : phase w z ≤ phase w z + 6*z^2 := by linarith only [sq_nonneg z]
  have hv' := add_le_add_right B.extra (phase w z)
  exact pressure C.pos (abs_slope P hr).1 hM (curve_nonneg P hr) h6
    (H.range _ hz).1 (H.range _ hz).2 hv hv' C.range (H.drift _ hz) h3 hc

end Step
end
end Erdos708.ProductClock.Moment
