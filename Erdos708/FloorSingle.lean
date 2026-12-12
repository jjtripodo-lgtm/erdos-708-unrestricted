module
public import Erdos708.FloorAtom

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 900000
namespace Erdos708.FloorKernels.Block
open Finset
noncomputable section

theorem tri_delta {t u : ℝ} (ht : 300 < t) (hu : 0 < u) :
    0 ≤ 1/2 - (1/(2*u)*t - triK u t) ∧
    1/2 - (1/(2*u)*t - triK u t) ≤ u/2400 := by
  have ht' : 0 < t := by linarith
  have hh : 0 < t/u := by positivity
  let f := t/u - floorK u t
  have h1 : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le hh.le)
  have h2 : 0 ≤ 1-f := by
    have hc : t/u < floorK u t + 1 := Nat.lt_floor_add_one _
    unfold f
    linarith
  have he : 1/2 - (1/(2*u)*t - triK u t) = f*(1-f)*u/(2*t) := by
    unfold triK f
    field_simp
    ring
  rw [he]
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg h1 h2) hu.le) (by positivity),?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 2*t)).mpr
  have hf : f*(1-f) ≤ 1/4 := by nlinarith [sq_nonneg (f-1/2)]
  nlinarith only [mul_le_mul_of_nonneg_right hf hu.le, mul_lt_mul_of_pos_right ht hu]

theorem floor_delta {t u : ℝ} (ht : 300 < t) (hu : 0 < u) :
    0 ≤ 1/u*t - floorK u t ∧ 1/u*t - floorK u t ≤ 1 := by
  have ht' : 0 < t := by linarith
  rw [show 1/u*t = t/u by ring]
  have hx : t/u < floorK u t+1 := Nat.lt_floor_add_one _
  exact ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),by linarith⟩

theorem single_tail (s : ℤ) {r : Row} (hr : 2 ≤ r.denom) {t : ℝ} (ht : 300 < t) :
    (s:ℝ) * (wt r * slope r.triangle (k r)*t - wt r * atom r.triangle (k r) t)
      ≤ atomTail s r := by
  have hu : 0 < k r := by
    have : 0 < r.denom := by omega
    unfold k
    positivity
  by_cases hb : r.triangle = true
  · simp only [slope,atom,atomTail,hb,↓reduceIte]
    obtain ⟨h1,h2⟩ := tri_delta ht hu
    have hh := mul_le_mul (le_max_right 0 (-(s:ℝ)*wt r)) h2 h1 (le_max_left _ _)
    linarith only [hh]
  simp only [slope,atom,atomTail,hb,Bool.false_eq_true,↓reduceIte]
  obtain ⟨h1,h2⟩ := floor_delta ht hu
  have hh := mul_le_mul (le_max_right 0 ((s:ℝ)*wt r)) h2 h1 (le_max_left _ _)
  linarith only [hh]


end
end Erdos708.FloorKernels.Block

