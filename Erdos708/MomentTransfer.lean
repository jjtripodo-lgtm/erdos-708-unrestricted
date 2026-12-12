module
public import Erdos708.MomentStep

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Set
noncomputable section

namespace Step
variable {K q a b p x w : ℝ} {g f : ℝ → ℝ}

/-- Local-to-global signed transfer. Left bounds cover the jump at
the t=3 switch without requiring differentiability or two-sided
continuity there. -/
theorem propagate (H : Step K q a b p x) (P : Delay g f)
    (U : ∀ i t, leftEnd i ≤ t → Controls g f i t) :
    transfer g f K (line K q b a) a b p x := by
  intro i w ht
  let C := slot g f (!i) K (w-x) b / b
  let F := fun z ↦ bound g f i (line K q b z) w z + z*C
  have ha := (H.args a ⟨le_rfl,H.order⟩).pos
  have hb := ha.trans_le H.order
  have htz (z : ℝ) (hz : a ≤ z) : leftEnd i ≤ phase w z :=
    ht.trans (phase_mono ha ((left_pos i).trans_le ht) hz)
  have h1 : F b ≤ F a := by
    apply descent H.order
    · intro z hz
      let v := level g f i (phase w z) + 3*z^2 * correction (phase w z)
           + 3*|q| * z + z^3 * line K q b z * 10*(w+12*z)
      refine ⟨|v+C|+1,by positivity,?_⟩
      intro y hy
      have h2 := left_bound P (ha.trans_le hy.1) hy.2 (htz y hy.1) (H.range z hz).1
      change bound g f i (line K q b z) w z - bound g f i (line K q b y) w y ≤
        (z-y)*v at h2
      have h3 := mul_le_mul_of_nonneg_left (le_abs_self (v+C)) (sub_nonneg.mpr hy.2)
      unfold F
      linarith only [h2,h3,hy.2]
    · intro z hz
      have h2 := htz z hz.1
      have h3 := H.increase P ⟨hz.1,hz.2.le⟩ h2 (U i _ h2)
      have hj := (bound_jet P K q b (ha.trans_le hz.1) h2).add
        ((Jet.identity z).mul (Jet.constant z C))
      apply hj.decreases _ hz.2
      unfold C
      linarith only [h3]
  unfold F at h1
  have he : line K q b b = K := by simp [line]
  rw [he] at h1
  have hstep := H.args b ⟨H.order,le_rfl⟩
  have hp : 0 < p := by linarith [hstep.large]
  have h2 : b*C - a*C = slot g f (!i) K (w-x) b / p := by
    unfold C
    rw [hstep.clock]
    field_simp
    ring
  linarith only [h1,h2]

end Step
end
end Erdos708.ProductClock.Moment
