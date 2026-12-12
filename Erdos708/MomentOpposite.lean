module
public import Erdos708.MomentChild
public import Erdos708.MomentPressure
public import Erdos708.MomentLipschitz
public import Erdos708.MomentTaylor

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {t u z x b K K0 w M L : ℝ}

/-- A child below the minus cap returns only the trivial lower bound.
When this happens the extra credit L is necessarily zero. -/
theorem child_term (P : Delay g f) (B : ChildBounds t (phase w b) x z b)
    (hz : 0 < z) (hb : z ≤ b) (hk : K-11/100000 ≤ K0) (h0 : 0 ≤ K0)
    (hl : 0 ≤ L)
    (hL : L = 0 ∨ (t ≤ 9 ∧ 2 ≤ t-1-25/1000 ∧
       ∀ v : ℝ, t-1-25/1000 ≤ v → v ≤ t-1+25/1000 → L ≤ slope g f i (v-1))) :
    slot g f (!i) K0 w b / b ≤ level g f (!i) (phase w b) +
       z^2*(1004/1000*correction (t-1-25/1000) - (K-11/100000)*L) := by
  have hb0 := hz.trans_le hb
  unfold slot
  rw [Bool.not_not]
  split
  · rename_i h
    have he : L = 0 := hL.resolve_right (fun h1 ↦
      (not_lt_of_ge (h1.2.1.trans B.lower)) h.2)
    rw [h.1,he]
    change b*g 2/b ≤ g (phase w b) + _
    rw [mul_div_cancel_left₀ _ hb0.ne',P.cap _ h.2.le,mul_zero,sub_zero]
    have hh := correction_pos (t-1-25/1000)
    exact le_add_of_nonneg_right (by positivity)
  · rename_i h
    have hs : L ≤ slope g f i (phase w b - 1) := by
      rcases hL with h1|h1
      · rw [h1]
        apply (abs_slope P _).1
        intro hi
        have he : 2 ≤ phase w b := le_of_not_gt fun ht ↦ h ⟨hi,ht⟩
        linarith
      · exact h1.2.2 _ B.lower (B.upper h1.1)
    have h1 := child_credit hz hb B.ratio h0 hk hs hl (correction_pos _).le
      (correction_mono B.lower)
    unfold bound
    rw [Bool.not_not]
    rw [show (b * level g f (!i) (phase w b) + b^3 *
        (correction (phase w b) - K0 * slope g f i (phase w b - 1))) / b =
        level g f (!i) (phase w b) + b^2 *
        (correction (phase w b) - K0 * slope g f i (phase w b - 1)) by
          field_simp]
    exact add_le_add_right h1 _

theorem child_profile (P : Delay g f) (B : ChildBounds t u x z b)
    (hz : 0 < z) (ht : leftEnd i ≤ t) (hm : 0 ≤ M)
    (hc : ∀ v : ℝ, t-1-25/1000 ≤ v → v ≤ t-1+25/1000 →
      curvature g f (!i) v ≤ M) :
    level g f (!i) u ≤ level g f (!i) (t-1) -
       slope g f (!i) (t-1) * ((1/z-x)*z) + M*((1/z-x)*z)^2/2 := by
  have hr : (!i) = true → 975/1000 ≤ t-1 := by
    cases i
    · change 2 ≤ t at ht
      intro _; linarith
    · simp
  apply le_trans _ (taylor P hr B.drift hm hc)
  rcases le_or_gt (x*z) t with h|h
  · cases i
    · apply P.upper_mono _ _ _ (B.forward h)
      change 2 ≤ t at ht
      linarith only [ht,(abs_le.mp B.drift).1]
    · exact P.lower_mono _ _ (B.forward h)
  · have h1 := (abs_le.mp B.drift).1
    rw [sub_mul,one_div,inv_mul_cancel₀ hz.ne'] at h1
    cases i
    · change 2 ≤ t at ht
      linarith
    · obtain ⟨h2,h3⟩ := B.flat h
      exact le_of_eq ((P.cap _ h2.le).trans (P.cap _ h3.le).symm)

end
end Erdos708.ProductClock.Moment
