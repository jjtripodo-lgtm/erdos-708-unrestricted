module
public import Erdos708.MomentExcess

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {n : ℕ} {t : ℝ}

private theorem corr (ht : grid n ≤ t) :
    S * correction (t-1-25/1000) ≤ hu (n-410) := by
  apply le_trans _ (h_grid (n-410)).2
  apply mul_le_mul_of_nonneg_left _ Spos.le
  by_cases hm : 410 ≤ n
  · apply correction_mono
    unfold grid at *
    rw [Nat.cast_sub hm]
    push_cast
    linarith only [ht]
  · rw [show n-410 = 0 by omega, correction_at (by norm_num [grid] : grid 0 ≤ 16/5)]
    exact correction_bound _

private theorem pay {x : ℝ} {a : ℕ} (b c : ℕ) (hc : 0 < c) (h : S*x ≤ a) :
    S * ((b:ℝ)/c*x) ≤ (up (b*a) c:ℝ) := by
  apply le_trans _ (round_up _ _ hc)
  rw [Nat.cast_mul]
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b)) hc'.le)
  exact le_of_eq (by ring)

private theorem pay_full (a : ℕ) : S * ((a:ℝ)/S) ≤ a :=
  (mul_div_cancel₀ _ Spos.ne').le

theorem cost_bound (P : Delay g f) (B : GridBounds g f) (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1)) :
    S * (8/100*slope g f (!i) (t-1) + 128/10000*((cold i n:ℝ)/S) +
      1004/1000*correction (t-1-25/1000) + 11/100000*((saved i n:ℝ)/S) +
      9/100*max ((t+16/100)*curvature g f (!i) (t-1) -
        3*slope g f (!i) (t-1) - (saved i n:ℝ)/S) 0) ≤ (cost i n:ℝ) := by
  have h₁ := pay 8 100 (by decide) ((narrow_window hn hn' ht ht').magnitude P B).2
  have h₂ := pay 128 10000 (by decide) (pay_full (cold i n))
  have h₃ := pay 1004 1000 (by decide) (corr ht)
  have h₄ := pay 11 100000 (by decide) (pay_full (saved i n))
  have h₅ := pay 9 100 (by decide) (excess_bound P B hn hn' ht ht')
  simp only [Nat.cast_ofNat] at h₁ h₂ h₃ h₄ h₅
  unfold cost
  simp only [Nat.cast_add,mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅

theorem controls_of_valid (P : Delay g f) (B : GridBounds g f)
    (hn : start i ≤ n) (hn' : n < 3600) (ht : grid n ≤ t) (ht' : t < grid (n+1))
    (h : valid i n = true) : Controls g f i t := by
  have hS := Spos
  refine ⟨(cold i n:ℝ)/S,(saved i n:ℝ)/S,by positivity,by positivity,?_,
    saved_credit P B hn hn' ht ht',?_⟩
  · intro u hl hu
    exact (le_div_iff₀ hS).mpr ((mul_comm _ _).le.trans ((wide_window hn hn' ht ht' hl hu).curve P B))
  apply lt_of_mul_lt_mul_left _ hS.le
  apply lt_of_le_of_lt (cost_bound P B hn hn' ht ht')
  have htg : leftEnd i ≤ t := (start_eq i).symm.le.trans ((grid_mono hn).trans ht)
  have hgrad := (gradient P B (i := i) (n := n+1) (by omega) (by omega)).1.trans
    (mul_le_mul_of_nonneg_left (P.slope_mono htg ht'.le) hS.le)
  unfold valid at h
  split at h
  · rename_i hn0
    have h₁ : grid (n+1) ≤ 16/5 :=
      (grid_mono (show n+1 ≤ 1280 by omega)).trans (by norm_num [grid])
    have h₂ := (mul_le_mul_of_nonneg_left (correction_mono ht) hS.le).trans (h_grid n).2
    rw [decay,ite_eq_left (ht'.trans_le h₁)]
    have h₃ : (cost i n:ℝ) + 3*(hu n:ℝ) < 6*(grad i (n+1) Nat.div D0 A0:ℝ) :=
      by exact_mod_cast (of_decide_eq_true h)
    linarith only [h₂,h₃,hgrad]
  · rename_i hn0
    have h₁ : 16/5 ≤ grid n :=
      (show (16/5:ℝ) ≤ grid 1280 by norm_num [grid]).trans (grid_mono (by omega))
    have h₂ := (h_grid (n+1)).1.trans
      (mul_le_mul_of_nonneg_left (correction_mono ht'.le) hS.le)
    rw [decay_eq (h₁.trans ht)]
    have h₃ : (cost i n:ℝ) < 6*(grad i (n+1) Nat.div D0 A0:ℝ) +
        5*(hd (n+1):ℝ) := by exact_mod_cast (of_decide_eq_true h)
    linarith only [h₂,h₃,hgrad]

end
end Erdos708.ProductClock.Moment
