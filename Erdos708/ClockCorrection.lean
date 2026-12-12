module
public import Erdos708.ClockStep
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Set
noncomputable section

/-- The exact positive correction; the max includes the whole negative
half-line because the lower child can be arbitrarily far below its cap. -/
def correction (t : ℝ) : ℝ := 85/1000 * ((16/5) / max (16/5) t)^8
def decay (t : ℝ) : ℝ := if t < 16/5 then 0 else 8*correction t/t

theorem correction_pos (t : ℝ) : 0 < correction t := by
  have hm : 0 < max (16/5 : ℝ) t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  unfold correction
  positivity

theorem correction_at {t : ℝ} (ht : t ≤ 16/5) : correction t = 85/1000 := by
  rw [correction, max_eq_left ht]
  norm_num

theorem correction_above {t : ℝ} (ht : 16/5 ≤ t) :
    correction t = 85/1000 * ((16/5)/t)^8 := by
  rw [correction, max_eq_right ht]

theorem correction_mono {u v : ℝ} (huv : u ≤ v) :
    correction v ≤ correction u := by
  have hu : 0 < max (16/5 : ℝ) u := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hm := max_le_max (le_refl (16/5:ℝ)) huv
  unfold correction
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (by norm_num) (hu.trans_le hm).le)
       (div_le_div_of_nonneg_left (by norm_num) hu hm) 8) (by norm_num)

theorem correction_bound (t : ℝ) : correction t ≤ 85/1000 := by
  rcases le_total t (16/5) with h|h
  · exact (correction_at h).le
  · exact (correction_mono h).trans (correction_at le_rfl).le

theorem correction_moment (t : ℝ) : t * correction t ≤ 28/100 := by
  rcases le_total t (16/5) with ht|ht
  · rw [correction_at ht]; linarith
  have hp : 0 < t := by linarith
  have hq : 16/5/t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hq' : 0 ≤ 16/5/t := by positivity
  rw [correction_above ht, pow_succ]
  have he : t * (85/1000 * ((16/5/t)^7 * (16/5/t))) = (16/5)*(85/1000)*(16/5/t)^7 := by
    field_simp
  rw [he]
  linarith only [pow_le_one₀ hq' hq (n := 7)]

theorem decay_nonneg (t : ℝ) : 0 ≤ decay t := by
  unfold decay
  split
  · exact le_rfl
  · have ht : 0 < t := by linarith
    have hh := correction_pos t
    positivity

theorem decay_eq {t : ℝ} (ht : 16/5 ≤ t) : t * decay t = 8 * correction t := by
  have h0 : 0 < t := by linarith
  rw [decay, ite_eq_right (not_lt_of_ge ht)]
  field_simp

theorem eighth_secant {t u : ℝ} (ht : 16/5 ≤ t) (hu : t < u) :
    8 * correction t * (u-t) ≤ (correction t - correction u) * (t+8*(u-t)) := by
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < u := ht0.trans hu
  have hx : 0 ≤ (u-t)/t := div_nonneg (sub_nonneg.mpr hu.le) ht0.le
  have hber : 1+8*((u-t)/t) ≤ (1+(u-t)/t)^8 := by
    have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ (u-t)/t by linarith) 8
    norm_num at hb
    exact hb
  have he : (1+(u-t)/t)^8 * correction u = correction t := by
    rw [correction_above ht,correction_above (ht.trans hu.le),
      show 1+(u-t)/t=u/t by field_simp; ring]
    field_simp
  have hh := mul_le_mul_of_nonneg_right hber (correction_pos u).le
  rw [he] at hh
  have hm := mul_le_mul_of_nonneg_left hh ht0.le
  rw [show t*((1+8*((u-t)/t))*correction u) = (t+8*(u-t))*correction u by
    field_simp] at hm
  linarith only [hm]

theorem correction_falls (t : ℝ) : falls correction t (decay t) := by
  intro ε hε
  by_cases ht : t < 16/5
  · refine ⟨16/5 - t, by linarith, ?_⟩
    intro u hu
    have h1 := hu.1
    have h2 : u ≤ 16/5 := by linarith [hu.2]
    rw [correction_at h2, correction_at ht.le,decay,ite_eq_left ht]
    nlinarith
  have ht' := le_of_not_gt ht
  have ht0 : 0 < t := by linarith
  have hk : 0 < decay t := pos_of_mul_pos_right
    ((decay_eq ht').symm ▸ (show 0 < 8*correction t by
      have := correction_pos t
      positivity)) ht0.le
  refine ⟨ε*t/(8*decay t), by positivity, ?_⟩
  intro u hu
  have hd := sub_pos.mpr hu.1
  have hsmall : (u-t)*(8*decay t) < ε*t :=
    (lt_div_iff₀ (by positivity)).mp (by linarith only [hu.2])
  have h1 : (decay t-ε)*(t+8*(u-t)) ≤ 8*correction t := by
    linarith only [hsmall,decay_eq ht',mul_pos hd hε]
  apply le_of_mul_le_mul_right _ (show 0 < t+8*(u-t) by linarith)
  linarith only [mul_le_mul_of_nonneg_right h1 hd.le,eighth_secant ht' hu.1]

end
end Erdos708.ProductClock
