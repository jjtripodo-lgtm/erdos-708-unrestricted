module
public import Erdos708.ClockCellArithmetic

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section

theorem decay_grid {g f : ℝ → ℝ} (B : GridBounds g f) {n : ℕ}
    (hn : 2760 ≤ n) (hu : n < 3200) :
    (g (grid n)+f (grid n)) * grid (n+1)^8 < 100 := by
  have hk := decay_pass
  rw [Erdos708.Slim.decay,Bool.and_eq_true] at hk
  have hm := span_elim hk.1 hn hu
  have hN : (D1 n+A1 n)*(n+1)^8 < 100*S*G^8 := of_decide_eq_true hm
  have hR : ((D1 n:ℝ)+A1 n)*((n:ℝ)+1)^8 < 100*S*(400:ℝ)^8 := by
    unfold G at hN
    exact_mod_cast hN
  have hg := (B.minus n (by omega)).2
  have hf := (B.plus n (by omega) (by omega)).2
  have hgr : grid (n+1)^8 = ((n:ℝ)+1)^8 / 400^8 := by
    rw [grid,div_pow,Nat.cast_add,Nat.cast_one]
  rw [hgr,←mul_div_assoc]
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 400^8)).mpr
  apply lt_of_mul_lt_mul_left _ Spos.le
  unfold grid
  linarith only [hR,mul_le_mul_of_nonneg_right (add_le_add hg hf)
    (show 0 ≤ ((n:ℝ)+1)^8 by positivity)]

theorem decay_band {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {t : ℝ} (ht : 69/10 ≤ t) (ht' : t < 8) :
    (g t + f t)*t^8 < 100 := by
  obtain ⟨n,hn,_,hl,hu⟩ := locate (k := 2760)
    (show grid 2760 ≤ t from (by norm_num [grid]; linarith)) (by linarith)
  have hn' : n < 3200 := by
    by_contra! h
    have h1 : 8 ≤ grid n :=
      (show (8:ℝ) ≤ grid 3200 by norm_num [grid]).trans (grid_mono h)
    linarith only [hl,h1,ht']
  have h2 : 19/20 ≤ grid n :=
    (show (19/20:ℝ) ≤ grid 2760 by norm_num [grid]).trans (grid_mono hn)
  have hg := add_le_add (P.lower_mono _ _ hl) (P.upper_mono _ _ h2 hl)
  exact lt_of_le_of_lt
    (mul_le_mul hg (pow_le_pow_left₀ (by linarith) hu.le 8)
      (by positivity) (add_nonneg (P.lower_pos _).le (P.upper_pos _ h2).le))
    (decay_grid B hn hn')

theorem eighth_ratio {t : ℝ} (ht : 8 ≤ t) : t^8 ≤ t*(t-1)^8 := by
  have h1 : t ≤ 8/7*(t-1) := by linarith
  have hr : (8/7:ℝ)^8 ≤ t := (show (8/7:ℝ)^8 ≤ 8 by norm_num).trans ht
  have h2 := pow_le_pow_left₀ (by linarith) h1 8
  rw [mul_pow] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right hr (by positivity))

theorem decay_tail {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {t : ℝ} (ht : 69/10 ≤ t) :
    (g t + f t)*t^8 < 100 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t-8)
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero] at hn
    exact decay_band P B ht (by linarith)
  | succ n ih =>
    rcases lt_or_ge t 8 with hh | hh
    · exact decay_band P B ht hh
    push_cast at hn
    have hs := ih (t := t-1) (by linarith) (by linarith)
    have hp := add_pos (P.lower_pos t) (P.upper_pos t (by linarith))
    have hq := P.tail t (by linarith)
    linarith only [hs, mul_le_mul_of_nonneg_left (eighth_ratio hh) hp.le,
      mul_le_mul_of_nonneg_right hq (show 0 ≤ (t-1)^8 by positivity)]

end
end Erdos708.ProductClock
