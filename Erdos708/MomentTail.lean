module
public import Erdos708.ClockTail
public import Erdos708.MomentData

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wide_pass : span 2360 2760
    (fun n ↦ decide ((D1 n+A1 n)*(n+1)^8 < 1000*S*G^8)) = true := by
  decide +kernel

theorem wide_grid {g f : ℝ → ℝ} (B : GridBounds g f) {n : ℕ}
    (hn : 2360 ≤ n) (hu : n < 2760) :
    (g (grid n)+f (grid n)) * grid (n+1)^8 < 1000 := by
  have hm := span_elim wide_pass hn hu
  have hN : (D1 n+A1 n)*(n+1)^8 < 1000*S*G^8 := of_decide_eq_true hm
  have hR : ((D1 n:ℝ)+A1 n)*((n:ℝ)+1)^8 < 1000*S*(400:ℝ)^8 := by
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

theorem wide_band {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {t : ℝ} (ht : 59/10 ≤ t) (ht' : t < 69/10) :
    (g t + f t)*t^8 < 1000 := by
  obtain ⟨n,hn,_,hl,hu⟩ := locate (k := 2360)
    (show grid 2360 ≤ t from (by norm_num [grid]; linarith)) (by linarith)
  have hn' : n < 2760 := by
    by_contra! h
    have h1 : 69/10 ≤ grid n :=
      (show (69/10:ℝ) ≤ grid 2760 by norm_num [grid]).trans (grid_mono h)
    linarith only [hl,h1,ht']
  have h2 : 19/20 ≤ grid n :=
    (show (19/20:ℝ) ≤ grid 2360 by norm_num [grid]).trans (grid_mono hn)
  have hg := add_le_add (P.lower_mono _ _ hl) (P.upper_mono _ _ h2 hl)
  exact lt_of_le_of_lt
    (mul_le_mul hg (pow_le_pow_left₀ (by linarith) hu.le 8)
      (by positivity) (add_nonneg (P.lower_pos _).le (P.upper_pos _ h2).le))
    (wide_grid B hn hn')


theorem wide_tail {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {t : ℝ} (ht : 59/10 ≤ t) : (g t+f t)*t^8 < 1000 := by
  rcases lt_or_ge t (69/10) with h|h
  · exact wide_band P B ht h
  · linarith only [decay_tail P B h]

theorem ratios {t u : ℝ} (ht : 9 ≤ t) (hu : t-1-25/1000 ≤ u) :
    t^8 ≤ 3*u^8 ∧ t^8 ≤ 8*(u-1)^8 ∧ t^8 ≤ 28*(u-2)^8 := by
  have h1 : t ≤ 9000/7975*u := by linarith
  have h2 : t ≤ 9000/6975*(u-1) := by linarith
  have h3 : t ≤ 9000/5975*(u-2) := by linarith
  have hp : 0 ≤ t := by linarith
  have h4 := pow_le_pow_left₀ hp h1 8
  have h5 := pow_le_pow_left₀ hp h2 8
  have h6 := pow_le_pow_left₀ hp h3 8
  rw [mul_pow] at h4 h5 h6
  exact ⟨h4.trans (mul_le_mul_of_nonneg_right
    (show (9000/7975 : ℝ)^8 ≤ 3 by norm_num) (by positivity)),
    h5.trans (mul_le_mul_of_nonneg_right
    (show (9000/6975 : ℝ)^8 ≤ 8 by norm_num) (by positivity)),
    h6.trans (mul_le_mul_of_nonneg_right
    (show (9000/5975 : ℝ)^8 ≤ 28 by norm_num) (by positivity))⟩

end
end Erdos708.ProductClock.Moment
