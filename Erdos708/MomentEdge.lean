module
public import Erdos708.MomentStep

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section
/-- Endpoint arithmetic common to finite and infinite bridges. -/
structure Edge (a b p : ℝ) : Prop where
  large : 600 < p
  clock : a = b-b/p
  pos : 0 < a
  top : b ≤ 5/32
namespace Edge
variable {a b p x K K' q : ℝ}
theorem order (H : Edge a b p) : a ≤ b := by
  have hp : 1 < p := by linarith [H.large]
  have hb : 0 < b := by
    have ho := H.pos
    rw [H.clock,show b-b/p=b*(1-1/p) by ring] at ho
    exact pos_of_mul_pos_left ho (sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0<p)).mpr (by linarith)))
  exact H.clock.le.trans (sub_le_self _ (div_nonneg hb.le (by linarith)))

theorem endpoint (H : Edge a b p) (K q : ℝ) : line K (a*q) b a = K+q/p := by
  have ha := H.pos
  have hb := ha.trans_le H.order
  have hp : 0 < p := by linarith [H.large]
  unfold line
  field_simp
  rw [H.clock]
  field_simp
  ring

theorem bounds (H : Edge a b p) {z : ℝ} (hz : z ∈ Icc a b) :
    1/b ≤ 1/z ∧ 1/z ≤ 1/a := by
  exact ⟨one_div_le_one_div_of_le (H.pos.trans_le hz.1) hz.2,
    one_div_le_one_div_of_le H.pos hz.1⟩

theorem compile (H : Edge a b p)
    (hr : ∀ z ∈ Icc a b, |1/z-x| ≤ 16/100 ∧
      ((0 ≤ 1/z-x ∧ 1/z-x ≤ 6/100) ∨ (250000 < p ∧ z < 1/12)))
    (hK : 0 ≤ K ∧ K ≤ 9/100) (hK' : 0 ≤ K' ∧ K' ≤ 9/100)
    (he : K' = line K q b a) (hinc : K' - K ≤ 11/100000)
    (hd : q-(1/b-x) ≤ 8/100*a) : Step K q a b p x := by
  have hm (z : ℝ) (hz : z ∈ Icc a b) :
      (K ≤ line K q b z ∧ line K q b z ≤ K') ∨
      (K' ≤ line K q b z ∧ line K q b z ≤ K) := by
    rw [he]
    unfold line
    obtain ⟨h₁,h₂⟩ := H.bounds hz
    rcases le_total 0 q with hq|hq
    · left
      exact ⟨le_add_of_nonneg_right (mul_nonneg hq (sub_nonneg.mpr h₁)),
        add_le_add_right (mul_le_mul_of_nonneg_left (show 1/z-1/b ≤ 1/a-1/b by linarith only [h₂]) hq) _⟩
    · right
      exact ⟨add_le_add_right (mul_le_mul_of_nonpos_left (show 1/z-1/b ≤ 1/a-1/b by linarith only [h₂]) hq) _,
        add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hq (sub_nonneg.mpr h₁))⟩
  refine ⟨H.order,fun z hz ↦ ⟨H.large,H.clock,hz,H.pos.trans_le hz.1,hz.2.trans H.top,
    (hr z hz).1,(hr z hz).2⟩,?_,?_,?_⟩
  · intro z hz
    rcases hm z hz with h|h
    · exact ⟨hK.1.trans h.1,h.2.trans hK'.2⟩
    · exact ⟨hK'.1.trans h.1,h.2.trans hK.2⟩
  · intro z hz
    rcases hm z hz with h|h <;> linarith only [h.2,hinc]
  · intro z hz
    linarith only [hd,(H.bounds hz).1,hz.1]

theorem ramp (H : Edge a b p) (hl : x ≤ 1/b) (hu : 1/a ≤ x+6/100)
    (hK : 0 ≤ K) (hK' : K' ≤ 9/100) (he : K' = K+(64/1000)/p) :
    Step K (a*(64/1000)) a b p x ∧ K' = line K (a*(64/1000)) b a := by
  have hp : 0 < p := by linarith [H.large]
  have hs : 0 ≤ (64/1000)/p := by positivity
  have he' := he.trans (H.endpoint _ _).symm
  refine ⟨H.compile ?_ ⟨hK,by linarith⟩ ⟨by linarith,hK'⟩ he' ?_ ?_,he'⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := H.bounds hz
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, Or.inl ⟨by linarith,by linarith⟩⟩
  · rw [he,add_sub_cancel_left]
    exact (div_le_iff₀ hp).mpr (by linarith [H.large])
  · linarith only [hl,H.pos]
end Edge
end
end Erdos708.ProductClock.Moment
