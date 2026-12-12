module
public import Erdos708.MomentShape
public import Erdos708.MomentChain

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
noncomputable section
namespace Endpoint
variable {a x e w K t κ : ℝ} {g f : ℝ → ℝ}

theorem fee (H : Endpoint a x e) (P : Terminal g f correction κ)
    (ht : 2 ≤ t) : t*correction t*a^2 ≤ 30/100*(1/x)^2 := by
  have hh : t*correction t ≤ 28/100 := by
    rcases le_total 3 t with h|h
    · exact (P.long t h).2
    · linarith only [h,mul_le_mul_of_nonneg_left (P.hcap t).2 (show 0 ≤ t by linarith)]
  have hx : 0 < x := by linarith only [H.large]
  have ha : a ≤ (1025/1000)*(1/x) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ hx]
    exact H.weight.2
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg a)).trans ?_
  have hh' := pow_le_pow_left₀ H.pos.le ha 2
  linarith only [hh',sq_nonneg (1/x)]

theorem short_normal (H : Endpoint a x e) {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1) :
    26/10*(polyHalf z+(11/100-e)/x) ≤
      89/100*(294/100*polyHalf z +14/10*extra x e -30/100*(1/x)^2) := by
  have hp : 0 ≤ polyHalf z := by
    unfold polyHalf
    nlinarith only [hz,mul_le_mul_of_nonneg_left hu hz]
  have hx : 0 < x := by linarith only [H.large]
  have hd : 1/x ≤ 1/6 := (div_le_iff₀ hx).mpr (by linarith only [H.large])
  have hh : 26/10*((11/100-e)/x) ≤ 89/100*(14/10*extra x e -30/100*(1/x)^2) := by
    unfold extra
    apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc,div_mul_cancel₀ _ hx.ne',mul_assoc,sub_mul,mul_assoc,
      div_mul_cancel₀ _ hx.ne',mul_assoc, sq (1/x),mul_assoc (1/x),div_mul_cancel₀ _ hx.ne']
    linarith only [hd,(abs_le.mp H.err).1]
  linarith only [hh,hp]

theorem upper_bound (H : Endpoint a x e) (D : Delay g f) (hk : 0 ≤ K)
    {i : Bool} (ht : leftEnd (!i) ≤ phase w a - 1) :
    bound g f i K w a ≤ a*level g f i (phase w a)+a^3*correction (phase w a) := by
  unfold bound
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg hk (D.slope_pos ht).le)) (pow_nonneg H.pos.le _)) _

theorem time_short (H : Endpoint a x e) (hw : 2*x ≤ w) (hu : w ≤ 3*x) :
    2 ≤ phase (w+1/2) a ∧ w/x+extra x e ≤ phase (w+1/2) a := by
  have hx : 0 < x := by linarith only [H.large]
  have hl := (le_div_iff₀ hx).mpr hw
  have h := H.shift hl ((div_le_iff₀ hx).mpr hu)
  rw [div_mul_cancel₀ _ hx.ne'] at h
  exact ⟨(hl.trans (le_add_of_nonneg_right H.extra_range.1)).trans h,h⟩

theorem short_gain (H : Endpoint a x e) (D : Delay g f)
    (P : Terminal g f correction κ) (hk : 0 ≤ K) (hw : 2*x ≤ w) (hu : w ≤ 3*x) :
    26/10*(polyHalf (w/x-2)+(11/100-e)/x) ≤
      w*(a*κ-bound g f false K (w+1/2) a) := by
  let t := phase (w+1/2) a
  have hx : 0 < x := by linarith only [H.large]
  have hw' : 0 < w := by linarith
  have hz := sub_nonneg.mpr ((le_div_iff₀ hx).mpr hw)
  have hz' : w/x-2 ≤ 1 := by linarith only [(div_le_iff₀ hx).mpr hu]
  obtain ⟨ht,hh⟩ := H.time_short hw hu
  have hs := P.short t _ _ hz hz' H.extra_range.1 H.extra_range.2 (by dsimp [t];linarith only [hh])
  have hm : bound g f false K (w+1/2) a ≤ a*g t+a^3*correction t :=
    H.upper_bound D hk (i:=false) (by change (19:ℝ)/20 ≤ phase _ _ -1;linarith only [ht])
  let R := a*κ-bound g f false K (w+1/2) a
  have hr : 294/100*polyHalf (w/x-2)+14/10*extra x e-30/100*(1/x)^2 ≤
      (w+1/2+6*a)*R := by
    have hu' := mul_le_mul_of_nonneg_left hm (show 0 ≤ w+1/2+6*a by linarith only [H.pos,hw'])
    have hid : (w+1/2+6*a)*(a*κ-(a*g t+a^3*correction t)) =
        t*(κ-g t)-t*correction t*a^2 := by unfold t phase;ring
    have hc : t*correction t*a^2 ≤ 30/100*(1/x)^2 := H.fee P ht
    unfold polyHalf R
    linarith only [hu',hid,hc,hs]
  have hp : 0 ≤ polyHalf (w/x-2) := by
    unfold polyHalf
    nlinarith only [hz,mul_le_mul_of_nonneg_left hz' hz]
  have hcost := H.short_normal hz hz'
  have hpos : 0 ≤ 26/10*(polyHalf (w/x-2)+(11/100-e)/x) :=
    mul_nonneg (by norm_num) (add_nonneg hp (div_nonneg (sub_nonneg.mpr (abs_le.mp H.err).2) hx.le))
  have htot := hcost.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  rw [←mul_assoc] at htot
  have hp' : 0 ≤ R := nonneg_of_mul_nonneg_right (hpos.trans htot)
    (by have := H.pos; positivity)
  exact htot.trans (mul_le_mul_of_nonneg_right (H.ratio hw) hp')

theorem long_gap (H : Endpoint a x e) (D : Delay g f)
    (P : Terminal g f correction κ) (hk : 0 ≤ K) (hw : 3*x ≤ w) :
    w*(bound g f false K (w+1/2) a+bound g f true K (w+1/2) a) ≤ 63/100 := by
  let t := phase (w+1/2) a
  have ht : 3 ≤ t := H.long_time hw
  have hw' : 0 < w := by linarith only [hw,H.large]
  have hm : bound g f false K (w+1/2) a ≤ a*g t+a^3*correction t :=
    H.upper_bound D hk (i:=false) (by change (19:ℝ)/20 ≤ t-1;linarith)
  have hu : bound g f true K (w+1/2) a ≤ a*f t+a^3*correction t :=
    H.upper_bound D hk (i:=true) (by change 2 ≤ t-1;linarith)
  let S := (a*g t+a^3*correction t)+(a*f t+a^3*correction t)
  have hs : 0 ≤ S := by
    have ha := H.pos
    have hg := D.lower_pos t
    have hf := D.upper_pos t (by linarith)
    have hc := (P.hcap t).1
    unfold S
    positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add hm hu) hw'.le).trans
    ((mul_le_mul_of_nonneg_right (show w ≤ w+1/2+6*a by linarith only [H.pos]) hs).trans ?_)
  have hid : (w+1/2+6*a)*S = t*(g t+f t)+2*(t*correction t)*a^2 := by
    unfold S t phase
    ring
  rw [hid]
  obtain ⟨h₁,h₂⟩ := P.long t ht
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg a),pow_le_pow_left₀ H.pos.le H.high 2]

end Endpoint
end
end Erdos708.ProductClock.Moment
