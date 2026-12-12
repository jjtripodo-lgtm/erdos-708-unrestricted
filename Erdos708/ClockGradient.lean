module
public import Erdos708.ClockDelay

@[expose] public section

set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section

theorem grid_mono {m n : ℕ} (h : m ≤ n) : grid m ≤ grid n := by
  unfold grid
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem grid_prev {n : ℕ} (h : 400 ≤ n) : grid n - 1 = grid (n-400) := by
  unfold grid
  rw [Nat.cast_sub h]
  norm_num
  ring

theorem grid_grad_data {a b c d n : ℕ} {g f : ℝ}
    (hn : 0 < n)
    (h1 : (a:ℝ) ≤ S*g ∧ S*g ≤ b) (h2 : (c:ℝ) ≤ S*f ∧ S*f ≤ d) :
    ((↑(G*(a+c)/n:ℕ)):ℝ) ≤ S*((g+f)/grid n) ∧
      S*((g+f)/grid n) ≤ up (G*(b+d)) n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : S*((g+f)/grid n) = (400*(S*g+S*f))/(n:ℝ) := by
    unfold grid
    ring
  rw [he]
  constructor
  · apply (round_down _ _ hn).trans
    push_cast
    apply div_le_div_of_nonneg_right _ hn'.le
    have hG : (G:ℝ) = 400 := by norm_num [G]
    rw [hG]
    linarith only [h1.1,h2.1]
  · apply le_trans _ (round_up _ _ hn)
    push_cast
    apply div_le_div_of_nonneg_right _ hn'.le
    have hG : (G:ℝ) = 400 := by norm_num [G]
    rw [hG]
    linarith only [h1.2,h2.2]

theorem gradient {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {i : Bool} {n : ℕ} (hn : start i ≤ n) (hn' : n ≤ 3600) :
    (grad i n Nat.div D0 A0 : ℝ) ≤ S*slope g f i (grid n) ∧
      S*slope g f i (grid n) ≤ (grad i n up D1 A1 : ℝ) := by
  have h0 := grid_mono hn
  rw [start_eq] at h0
  rw [slope_eq h0]
  cases i
  · change 800 ≤ n at hn
    have h1 := grid_grad_data (n := n) (by omega) (B.minus _ hn')
      (B.plus (n-400) (by omega) (by omega))
    rw [grid_prev (by omega : 400 ≤ n)]
    simp only [grad,Bool.not_false,Bool.true_and,Bool.false_and,decide_eq_true_eq,not_lt_of_ge hn,ite_false,Bool.false_eq_true]
    exact h1
  · change 380 ≤ n at hn
    by_cases hl : n ≤ 1200
    · have hl' : grid n ≤ 3 := by
        have hq := grid_mono hl
        norm_num [grid] at hq ⊢
        exact hq
      have h2 := P.first _ h0 hl'
      change (grad true n Nat.div D0 A0 : ℝ) ≤ S*((f (grid n) + g (grid n-1))/grid n) ∧
        S*((f (grid n) + g (grid n-1))/grid n) ≤ (grad true n up D1 A1 : ℝ)
      rw [h2]
      have he : (S:ℝ)*((2/grid n)/grid n) =
          (↑(2*S*G*G:ℕ):ℝ)/(↑(n*n:ℕ):ℝ) := by
        unfold grid G
        push_cast
        ring
      rw [he]
      have hnn : 0 < n*n := Nat.mul_pos (by omega) (by omega)
      simp only [grad,Bool.not_true,Bool.true_and,Bool.false_and,decide_eq_true_eq,hl,ite_false,ite_true,Bool.false_eq_true]
      exact ⟨round_down (2*S*G*G) _ hnn,round_up (2*S*G*G) _ hnn⟩
    · have h1 := grid_grad_data (n := n) (by omega) (B.plus n hn hn')
        (B.minus (n-400) (by omega))
      rw [grid_prev (by omega : 400 ≤ n)]
      simp only [grad,Bool.not_true,Bool.true_and,Bool.false_and,decide_eq_true_eq,hl,ite_false,ite_true,Bool.false_eq_true]
      exact h1

end
end Erdos708.ProductClock
