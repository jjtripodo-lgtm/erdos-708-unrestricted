module
public import Erdos708.MomentJet
public import Erdos708.MomentLeft

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
noncomputable section

/-- Negative derivative with respect to z, not with respect to 1/z. -/
def gain (g f : ℝ → ℝ) (i : Bool) (K q w z : ℝ) :=
  let t := phase w z
  let r := t-1
  let v := t+6*z^2
  level g f (!i) r + z^2*(6*slope g f i t - 3*correction t + v*decay t +
      K*(3*slope g f (!i) r - v*curvature g f (!i) r)) -
    z*q*slope g f (!i) r

theorem phase_jet (w z : ℝ) : Jet (phase w) z (w+12*z) := by
  let r := Jet.identity z
  have a := r.mul ((Jet.constant z w).add ((Jet.constant z 6).mul r))
  convert a using 1
  · rfl
  · ring

theorem line_jet {z : ℝ} (K q b : ℝ) (hz : 0 < z) :
    Jet (line K q b) z (-q/z^2) := by
  have a := (Jet.constant z K).add ((Jet.constant z q).mul
    ((Jet.reciprocal hz).sub (Jet.constant z (1/b))))
  convert a using 1
  · rfl
  · ring

theorem bound_jet {g f : ℝ → ℝ} (P : Delay g f) {i : Bool}
    {w z : ℝ} (K q b : ℝ) (hz : 0 < z) (ht : leftEnd i ≤ phase w z) :
    Jet (fun y ↦ bound g f i (line K q b y) w y) z
      (-gain g f i (line K q b z) q w z) := by
  have hv := (left_pos i).trans_le ht
  have hphase := phase_jet w z
  have hinc := fun y hy ↦ phase_strict hz hv (y := y) hy
  have hs := hphase.sub (Jet.constant z 1)
  have h1 := (level_jet P (i := i) (t := phase w z)
    (by intro hi; subst i; exact ht)).comp hphase hinc
  have h2 := (correction_jet (phase w z)).comp hphase hinc
  have h3 := Jet.comp (G := fun y ↦ phase w y - 1) (x := z) (slope_jet P (opp_domain ht)) hs
    (fun y hy ↦ sub_lt_sub_right (hinc y hy) 1)
  have h4 := h2.sub ((line_jet K q b hz).mul h3)
  have r := Jet.identity z
  have r3 : Jet (fun y : ℝ ↦ y^3) z (3*z^2) := by
    convert (r.mul r).mul r using 1
    · funext; ring
    · ring
  have j := (r.mul h1).add (r3.mul h4)
  have he : phase w z*slope g f i (phase w z) =
      level g f i (phase w z) + level g f (!i) (phase w z-1) := by
    rw [slope_eq ht,mul_div_cancel₀ _ hv.ne']
  convert j using 1
  · rfl
  unfold gain
  dsimp only
  have hc : z^3*(-q/z^2) = -z*q := by field_simp
  rw [show w+12*z=(phase w z+6*z^2)/z by unfold phase; field_simp; ring]
  have hdz := div_mul_cancel₀ (phase w z+6*z^2) hz.ne'
  linarith only [he,congrArg (fun x ↦ x*slope g f (!i) (phase w z-1)) hc,
    congrArg (fun x ↦ x*slope g f i (phase w z)) hdz,
    congrArg (fun x ↦ z^2*x*decay (phase w z)) hdz,
    congrArg (fun x ↦ z^2*x*line K q b z*curvature g f (!i) (phase w z-1)) hdz]

end
end Erdos708.ProductClock.Moment
