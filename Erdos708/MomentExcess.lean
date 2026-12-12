module
public import Erdos708.MomentCurve

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section

variable {g f : ℝ → ℝ} {i : Bool} {n : ℕ} {t : ℝ}

theorem saved_credit (P : Delay g f) (B : GridBounds g f) (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1)) :
    (saved i n:ℝ)/S = 0 ∨ (t ≤ 9 ∧ 2 ≤ t-1-25/1000 ∧
      ∀ u : ℝ, t-1-25/1000 ≤ u → u ≤ t-1+25/1000 →
        (saved i n:ℝ)/S ≤ slope g f i (u-1)) := by
  by_cases h : 1210 ≤ n
  · right
    have h1 := (grid_mono h).trans ht
    have h2 := ht'.le.trans (grid_mono (show n+1 ≤ 3600 by omega))
    norm_num [grid] at h1 h2
    have h3 : 2 ≤ t-1-25/1000 := by linarith only [h1]
    refine ⟨h2,h3,?_⟩
    intro u hu hu'
    have W := wide_window hn hn' ht ht' hu hu'
    have hw : leftEnd (!i) ≤ u := le_trans (by cases i <;> norm_num [leftEnd] :
      leftEnd (!i) ≤ 2) (h3.trans hu)
    have hleft : leftEdge (!i) (n-410) = n-410 := by
      cases i
      · rfl
      · simp only [leftEdge,Bool.not_true,Bool.false_eq_true,ite_false]
        exact max_eq_right (by omega)
    have W' := W.shift hw
    rw [Bool.not_not,hleft,Nat.sub_sub,Nat.sub_sub] at W'
    rw [saved,ite_eq_left h]
    exact (div_le_iff₀ Spos).mpr ((W'.magnitude P B).1.trans_eq (mul_comm _ _))
  · left
    simp [saved,h]

private theorem cut_sub {a b c : ℕ} :
    (a:ℝ)-b-c ≤ ((a-b-c:ℕ):ℝ) := by
  apply sub_le_iff_le_add.mpr
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (by omega : a ≤ a-b-c+c+b)

theorem excess_bound (P : Delay g f) (B : GridBounds g f) (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1)) :
    S * max ((t+16/100)*curvature g f (!i) (t-1) -
      3*slope g f (!i) (t-1) - (saved i n:ℝ)/S) 0 ≤ excess i n := by
  have W := narrow_window hn hn' ht ht'
  have hc := W.curve P B
  have hl := (W.magnitude P B).1
  have hpos := (left_pos i).trans_le ((start_eq i).symm.le.trans ((grid_mono hn).trans ht))
  have hm : t+16/100 ≤ ((n:ℝ)+65)/400 := by
    unfold grid at ht'
    push_cast at ht'
    linarith
  have hv := (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ t+16/100)).trans
    (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  have hround := round_up ((n+65)*ceilCurve (!i) (n-400) (n+1-400)) 400 (by decide)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat] at hround
  have hu := cut_sub (a := up ((n+65)*ceilCurve (!i) (n-400) (n+1-400)) 400)
    (b := 3*floorSlope (!i) (n-400) (n+1-400)) (c := saved i n)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hu
  have hcancel := mul_div_cancel₀ (saved i n:ℝ) Spos.ne'
  rw [mul_max_of_nonneg _ _ Spos.le,mul_zero]
  refine max_le ?_ (Nat.cast_nonneg _)
  unfold excess
  linarith only [hv,hl,hround,hu,hcancel]

end
end Erdos708.ProductClock.Moment
