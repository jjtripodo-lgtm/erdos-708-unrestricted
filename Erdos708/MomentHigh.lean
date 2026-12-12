module
public import Erdos708.MomentEdge
public import Erdos708.MomentShape

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section
/-- E denotes the value immediately AFTER the p-jump. -/
structure High (a b p x E : ℝ) : Prop extends Edge a b p where
  huge : 250000 < p
  low : 122/10 ≤ x
  small : x^2 ≤ 2/100*p
  err : |E| ≤ 11/100
  lower : E - x/p - 61/1000/x ≤ 1/b-x
  upper : 1/a-x ≤ E+25/1000
namespace High
variable {a b p x E K K' : ℝ}
theorem tiny (H : High a b p x E) : 0 ≤ x/p ∧ x/p ≤ 1/500 := by
  have hp : 0 < p := by linarith [H.huge]
  refine ⟨div_nonneg (by linarith [H.low]) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  nlinarith only [H.small,mul_nonneg (show 0 ≤ x by linarith [H.low])
    (show 0 ≤ x-10 by linarith [H.low])]
theorem drift (H : High a b p x E) :
    a*(x*(E-x/(2*p)))-(1/b-x) ≤ 8/100*a := by
  have hp : 0 < p := by linarith [H.huge]
  have hx : 0 < x := by linarith [H.low]
  have hb := H.pos.trans_le H.order
  have h1 := mul_le_mul_of_nonneg_left H.lower hx.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne'] at h1
  have h2 := (div_le_iff₀ hp).mpr H.small
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp H.err).1 H.tiny.1
  have h4 := mul_le_mul_of_nonneg_left H.tiny.2 H.tiny.1
  have h5 := H.tiny.2
  apply le_of_mul_le_mul_left _ (show 0 < 1/b by positivity)
  have he : 1/b*a = 1-1/p := by rw [H.clock]; field_simp
  rw [mul_sub, ← mul_assoc, he,mul_left_comm (1/b) (8/100),he,←mul_assoc, sub_mul,one_mul,
    show 1/p*x=x/p by ring]
  have h6 : 1/p ≤ x/p := div_le_div_of_nonneg_right (by linarith [H.low]) hp.le
  rw [show x/(2*p)=x/p/2 by ring]
  rw [show x^2/p = x*(x/p) by ring] at h2
  linarith only [h1,h2,h3,h4,h5,h6,sq_nonneg (1/b-x)]

theorem args (H : High a b p x E) {z : ℝ} (hz : z ∈ Icc a b) :
    |1/z-x| ≤ 16/100 ∧ 250000 < p ∧ z < 1/12 := by
  have hx : 0 < x := by linarith [H.low]
  have h1 : 61/1000/x ≤ 6/1000 := (div_le_iff₀ hx).mpr (by linarith [H.low])
  obtain ⟨h2,h3⟩ := H.bounds hz
  obtain ⟨h4,h5⟩ := abs_le.mp H.err
  have h6 : -(16/100) ≤ 1/z-x := by linarith only [h1,h2,h4,H.lower,H.tiny.2]
  refine ⟨abs_le.mpr ⟨h6,by linarith only [H.upper,h3,h5]⟩,H.huge,?_⟩
  have h7 : 12 < 1/z := by linarith only [h6,H.low]
  exact (lt_div_iff₀ (by norm_num : (0:ℝ)<12)).mpr
    (by linarith only [(lt_div_iff₀ (H.pos.trans_le hz.1)).mp h7])

theorem endpoint (H : High a b p x E) : Endpoint a x E :=
  ⟨by linarith [H.low], H.pos,H.order.trans H.top,(H.args ⟨le_rfl,H.order⟩).1,H.err,Or.inr H.upper⟩

theorem assemble (H : High a b p x E) (hK : 0 ≤ K ∧ K ≤ 9/100)
    (hK' : 0 ≤ K' ∧ K' ≤ 9/100) (he : K' = K + x/p*(E-x/(2*p))) :
    Step K (a*(x*(E-x/(2*p)))) a b p x ∧ K' = line K (a*(x*(E-x/(2*p)))) b a := by
  have he' : K' = line K (a*(x*(E-x/(2*p)))) b a := by
    rw [H.toEdge.endpoint,he]
    ring
  refine ⟨H.compile (fun z hz ↦ ⟨(H.args hz).1,Or.inr (H.args hz).2⟩) hK hK' he' ?_ H.drift,he'⟩
  have hp : 0 < p := by linarith [H.huge]
  have h1 : x ≤ 1/2000*p := by
    nlinarith only [H.small,H.huge,sq_nonneg (x-40)]
  have h2 := (div_le_iff₀ hp).mpr h1
  have h3 : E-x/(2*p) ≤ 11/100 := by
    rw [show x/(2*p)=x/p/2 by ring]
    linarith only [(abs_le.mp H.err).2,H.tiny.1]
  linarith only [he,h2,mul_le_mul_of_nonneg_left h3 H.tiny.1]
end High
end
end Erdos708.ProductClock.Moment
