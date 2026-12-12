module
public import Erdos708.MomentGrid
public import Erdos708.MomentData
public import Erdos708.ClockGradient

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section

/-- A zero left index denotes an unrestricted negative extension of
the lower profile, on which both slope and curvature vanish. -/
structure Window (i : Bool) (a b : ℕ) (t : ℝ) : Prop where
  base : i = true → 380 ≤ a
  left : a = 0 ∨ grid a ≤ t
  right : t ≤ grid b
  cap : b ≤ 3600

variable {g f : ℝ → ℝ} {i : Bool} {a b : ℕ} {t : ℝ}

theorem Window.edge (W : Window i a b t) (ht : leftEnd i ≤ t) :
    start i ≤ leftEdge i a ∧ grid (leftEdge i a) ≤ t ∧ leftEdge i a ≤ b := by
  have hl : start i ≤ leftEdge i a := by
    cases i
    · exact le_max_left _ _
    · exact W.base rfl
  have hm : grid (leftEdge i a) ≤ t := by
    rcases W.left with hx|hx
    · cases i
      · rw [hx]
        exact (show grid (leftEdge false 0) = leftEnd false by norm_num [grid,leftEdge,leftEnd]).le.trans ht
      · have := W.base rfl
        omega
    · cases i
      · have h2 : grid 800 ≤ t := (start_eq false).le.trans ht
        unfold leftEdge
        simp only [Bool.false_eq_true,ite_false]
        rcases le_total 800 a with hl|hl
        · rw [max_eq_right hl]
          exact hx
        · rw [max_eq_left hl]
          exact h2
      · exact hx
  refine ⟨hl,hm,?_⟩
  have hh := hm.trans W.right
  unfold grid at hh
  exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<400)).mp hh

theorem Window.shift (W : Window i a b t) (ht : leftEnd i ≤ t) :
    Window (!i) (leftEdge i a-400) (b-400) (t-1) := by
  obtain ⟨hl,hm,hb⟩ := W.edge ht
  refine ⟨?_,?_,?_,by have := W.cap; omega⟩
  · cases i
    · change 800 ≤ leftEdge false a at hl
      intro; omega
    · simp
  · rcases le_or_gt (leftEdge i a) 400 with h|h
    · exact Or.inl (by omega)
    · right
      rw [←grid_prev h.le]
      linarith only [hm]
  by_cases h : 400 ≤ b
  · rw [←grid_prev h]
    linarith only [W.right]
  · have hs := W.right
    unfold grid at *
    have h' : (b:ℝ) ≤ 400 := by exact_mod_cast (by omega : b ≤ 400)
    rw [Nat.sub_eq_zero_of_le (by omega : b ≤ 400),Nat.cast_zero]
    linarith only [h',hs]

theorem Window.magnitude (W : Window i a b t) (P : Delay g f) (B : GridBounds g f) :
    (floorSlope i a b : ℝ) ≤ S*slope g f i t ∧
    S*slope g f i t ≤ (ceilSlope i a b : ℝ) := by
  by_cases ht : leftEnd i ≤ t
  · obtain ⟨hl,hm,hb⟩ := W.edge ht
    have h₁ := (gradient P B (hl.trans hb) W.cap).1.trans
      (mul_le_mul_of_nonneg_left (P.slope_mono ht W.right) Spos.le)
    have h₂ := (mul_le_mul_of_nonneg_left (P.slope_mono
      ((start_eq i).symm.le.trans (grid_mono hl)) hm) Spos.le).trans
      (gradient P B hl (hb.trans W.cap)).2
    cases i
    · change 800 ≤ leftEdge false a at hl
      have hn : ¬b < 800 := not_lt_of_ge (hl.trans hb)
      by_cases ha : a < 800
      · simp only [floorSlope,ceilSlope,Bool.not_false,true_and,ha,hn,ite_true,ite_false,Nat.cast_zero]
        have hup := P.slope_mono (show leftEnd false ≤ (2:ℝ) from le_rfl)
          (show 2 ≤ t from ht)
        rw [P.slope_top] at hup
        exact ⟨mul_nonneg Spos.le (P.slope_pos ht).le,
          (mul_le_mul_of_nonneg_left hup Spos.le).trans_eq (mul_one _)⟩
      · simp only [floorSlope,ceilSlope,Bool.not_false,true_and,ha,hn,ite_false]
        have he : leftEdge false a = a := max_eq_right (le_of_not_gt ha)
        rw [he] at h₂
        exact ⟨h₁,h₂⟩
    · exact ⟨h₁,h₂⟩
  cases i
  · have ht' : t < 2 := lt_of_not_ge ht
    have ha : a < 800 := by
      rcases W.left with h|h
      · omega
      · exact lt_of_not_ge (fun ha ↦ ht (((start_eq false).symm.le.trans (grid_mono ha)).trans h))
    simp [floorSlope,ha,slope,ht']
  · have ha := W.base rfl
    rcases W.left with h|h
    · omega
    · exact (ht (((start_eq true).symm.le.trans (grid_mono ha)).trans h)).elim

end
end Erdos708.ProductClock.Moment
