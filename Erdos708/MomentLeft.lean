module
public import Erdos708.MomentLipschitz

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {s z y w K q b : ℝ}

theorem phase_strict (hz : 0 < z) (ht : 0 < phase w z) (hy : z < y) :
    phase w z < phase w y := by
  unfold phase at *
  have h1 := pos_of_mul_pos_right ht hz.le
  linarith only [mul_pos (sub_pos.mpr hy)
    (show 0 < w+6*z+6*y by linarith)]

theorem phase_mono (hz : 0 < z) (ht : 0 < phase w z) (hy : z ≤ y) :
    phase w z ≤ phase w y := by
  rcases hy.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (phase_strict hz ht h).le

theorem opp_domain (ht : leftEnd i ≤ s) : (!i) = true → 19/20 ≤ s-1 := by
  cases i
  · change 2 ≤ s at ht
    intro _; linarith
  · simp

theorem line_left (hy : 0 < y) (hz : y ≤ z) (hk : 0 ≤ line K q b z) :
    y^3 * line K q b y - z^3 * line K q b z ≤ (z-y)*|q| * z := by
  have hz0 := hy.trans_le hz
  have h1 : y^3 * line K q b y =
      y^3 * line K q b z + (z-y)*q*(y^2/z) := by
    unfold line
    have h2 : y^3 * q * (1/y - 1/z) = (z-y)*q*(y^2/z) := by field_simp
    linarith only [h2]
  have h3 : y^2/z ≤ z := by
    apply (div_le_iff₀ hz0).mpr
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy.le hz 3) hk
  have h5 := mul_le_mul (le_abs_self q) h3 (by positivity) (abs_nonneg _)
  linarith only [h1,h4,mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr hz)]

theorem left_bound (P : Delay g f) (hy : 0 < y) (hz : y ≤ z)
    (ht : leftEnd i ≤ phase w y) (hk : 0 ≤ line K q b z) :
    bound g f i (line K q b z) w z - bound g f i (line K q b y) w y ≤
      (z-y)*(level g f i (phase w z) + 3*z^2 * correction (phase w z)
           + 3*|q| * z + z^3 * line K q b z * 10*(w+12*z)) := by
  have hz0 := hy.trans_le hz
  have ht1 := phase_mono hy ((left_pos i).trans_le ht) hz
  have hg := P.mono ht ht1
  have hh := correction_mono ht1
  have hh0 := correction_pos (phase w z)
  have hbasic :
      z * level g f i (phase w z) + z^3*correction (phase w z) ≤
      y * level g f i (phase w y) + y^3*correction (phase w y) +
      (z-y)*(level g f i (phase w z)+3*z^2*correction (phase w z)) := by
    have hp : 0 ≤ (z-y)^2*(2*z+y)*correction (phase w z) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hg hy.le, hp,
      mul_le_mul_of_nonneg_left hh (show 0 ≤ y^3 by positivity)]
  have hs := opp_domain ht
  obtain ⟨hl,hu⟩ := abs_slope P hs
  have hp := sub_nonneg.mpr hz
  have h1 := mul_le_mul (line_left hy hz hk) hu hl (by positivity)
  have h2 := slope_lip P hs (show phase w y-1 ≤ phase w z-1 by linarith)
  have h3 : phase w z - phase w y ≤ (z-y)*(w+12*z) := by
    unfold phase
    linarith only [sq_nonneg (z-y)]
  have h4 : slope g f (!i) (phase w y-1) - slope g f (!i) (phase w z-1) ≤
      10*((z-y)*(w+12*z)) := by linarith only [h2,h3]
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ z^3*line K q b z by positivity)
  unfold bound
  linarith only [hbasic,h1,h5]

end
end Erdos708.ProductClock.Moment
