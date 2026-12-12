module
public import Erdos708.ClockGradient

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section

def loss (i : Bool) (n : ℕ) : ℕ :=
  if i && n-406 < 800 && 800 ≤ n+1-G then S else grad (!i) (n-406) up D1 A1

def CompactGain (g f : ℝ → ℝ) (i : Bool) (t : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧
   (∀ s : ℝ, t-1-15/1000 ≤ s → s ≤ t-1 → leftEnd (!i) ≤ s →
      slope g f (!i) s ≤ M) ∧
   52/100*M + 1004/1000*correction (t-1-15/1000) <
     8*slope g f i t - 3*correction t + t*decay t

theorem cell_pass {i : Bool} {n : ℕ} (hn : start i ≤ n) (hn' : n < 3600) :
    cell i n = true := by
  have hk := differential_pass
  rw [differential,Bool.and_eq_true] at hk
  cases i
  · exact span_elim hk.1 hn hn'
  · exact span_elim hk.2 hn hn'

theorem cell_nat {i : Bool} {n : ℕ} (hn : start i ≤ n) (hn' : n < 3600) :
    let bound := up (52*loss i n) 100 + up (1004*hu (n-406)) 1000
    (if n < 1280 then bound + 3*hu n < 8*grad i (n+1) Nat.div D0 A0
     else bound < 8*grad i (n+1) Nat.div D0 A0 + 5*hd (n+1)) := by
  have h := cell_pass hn hn'
  unfold cell at h
  dsimp only at h ⊢
  split
  · rename_i hn0
    rw [ite_eq_left (show n < R from hn0)] at h
    exact of_decide_eq_true h
  · rename_i hn0
    rw [ite_eq_right (show ¬ n < R from hn0)] at h
    exact of_decide_eq_true h

theorem trunc_time {n : ℕ} {t : ℝ} (ht : grid n ≤ t) :
    S * correction (t-1-15/1000) ≤ hu (n-406) := by
  apply le_trans _ (h_grid (n-406)).2
  apply mul_le_mul_of_nonneg_left _ Spos.le
  by_cases hm : 406 ≤ n
  · apply correction_mono
    unfold grid at *
    rw [Nat.cast_sub hm]
    push_cast
    linarith only [ht]
  · have h0 : n-406 = 0 := by omega
    rw [h0,correction_at (by norm_num [grid] : grid 0 ≤ 16/5)]
    exact correction_bound _

theorem cell_lift {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {i : Bool} {n : ℕ} {t : ℝ} (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1)) :
    52/100*((loss i n:ℝ)/S) + 1004/1000*correction (t-1-15/1000) <
       8*slope g f i t - 3*correction t + t*decay t := by
  have hi := cell_nat hn hn'
  dsimp only at hi
  have htg : leftEnd i ≤ t := (start_eq i).symm.le.trans ((grid_mono hn).trans ht)
  have hgrad := (gradient P B (i := i) (n := n+1) (by omega) (by omega)).1.trans
    (mul_le_mul_of_nonneg_left (P.slope_mono htg ht'.le) Spos.le)
  have hchild := trunc_time ht
  have hl := round_up (52*loss i n) 100 (by norm_num)
  have hr := round_up (1004*hu (n-406)) 1000 (by norm_num)
  push_cast at hl hr
  apply lt_of_mul_lt_mul_left _ Spos.le
  have hhdiv : (S:ℝ) * ((loss i n:ℝ)/S) = loss i n := mul_div_cancel₀ _ Spos.ne'
  split at hi
  · rename_i hn0
    have hn1 : grid (n+1) ≤ 16/5 :=
      (grid_mono (show n+1 ≤ 1280 by omega)).trans (by norm_num [grid])
    have hhh := (mul_le_mul_of_nonneg_left (correction_mono ht) Spos.le).trans (h_grid n).2
    rw [decay, ite_eq_left (ht'.trans_le hn1)]
    have hnat : ((up (52*loss i n) 100 : ℕ):ℝ) +
        ↑(up (1004*hu (n-406)) 1000) + 3*(hu n:ℝ) < 8*(grad i (n+1) Nat.div D0 A0:ℝ) :=
      by exact_mod_cast hi
    linarith only [hnat,hl,hr,hgrad,hchild,hhh,hhdiv]
  · rename_i hn0
    have hn1 : 16/5 ≤ grid n :=
      (show (16/5:ℝ) ≤ grid 1280 by norm_num [grid]).trans (grid_mono (by omega))
    have hhh := (h_grid (n+1)).1.trans
      (mul_le_mul_of_nonneg_left (correction_mono ht'.le) Spos.le)
    rw [decay_eq (hn1.trans ht)]
    have hnat : ((up (52*loss i n) 100 : ℕ):ℝ) +
        ↑(up (1004*hu (n-406)) 1000) < 8*(grad i (n+1) Nat.div D0 A0:ℝ) +
        5*(hd (n+1):ℝ) := by exact_mod_cast hi
    linarith only [hnat,hl,hr,hgrad,hchild,hhh,hhdiv]

end
end Erdos708.ProductClock
