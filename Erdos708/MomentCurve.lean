module
public import Erdos708.MomentWindow

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
variable {g f : ℝ → ℝ} {i : Bool} {a b : ℕ} {t : ℝ}

theorem Window.curve (W : Window i a b t) (P : Delay g f) (B : GridBounds g f) :
    S * curvature g f i t ≤ (ceilCurve i a b : ℝ) := by
  by_cases ht : leftEnd i ≤ t
  · obtain ⟨hl,hm,hb⟩ := W.edge ht
    have hn : ¬((!i) = true ∧ b < 800) := by
      cases i
      · change 800 ≤ leftEdge false a at hl
        intro h; exact h.2.not_ge (hl.trans hb)
      · simp
    have hn' : ¬((!i) = true ∧ t < 2) := by
      cases i
      · change 2 ≤ t at ht
        simp [not_lt_of_ge ht]
      · simp
    let v := leftEdge i a
    have hv : 0 < v := by
      have ha : 0 < start i := by cases i <;> decide
      exact ha.trans_le hl
    have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
    have hA : Window i v b t := ⟨by cases i; simp; exact fun _ ↦ hl, Or.inr hm,W.right,W.cap⟩
    have hm1 := (hA.magnitude P B).2
    have hm2 := ((W.shift ht).magnitude P B).2
    have ht' := (left_pos i).trans_le ht
    simp only [curvature,hn',ite_false,ceilCurve,hn]
    apply le_trans _ (round_up _ _ hv)
    push_cast
    rw [←mul_div_assoc]
    apply le_trans (div_le_div_of_nonneg_right
      (by linarith only [hm1,hm2] :
        (S:ℝ)*(2*slope g f i t+slope g f (!i) (t-1)) ≤
        2*(ceilSlope i v b:ℝ)+ceilSlope (!i) (v-400) (b-400)) ht'.le)
    rw [show ∀ u : ℝ, u*400/v = u/grid v by
      intro u; unfold grid; rw [div_div_eq_mul_div]]
    exact div_le_div_of_nonneg_left (by positivity) (by unfold grid; positivity) hm
  cases i
  · have hl : t < 2 := lt_of_not_ge ht
    simp [curvature,hl]
  · have ha := W.base rfl
    rcases W.left with h|h
    · omega
    · exact (ht (((start_eq true).symm.le.trans (grid_mono ha)).trans h)).elim

theorem narrow_window {n : ℕ} (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1)) :
    Window (!i) (n-400) (n+1-400) (t-1) := by
  have hh := (start_eq i).symm.le.trans ((grid_mono hn).trans ht)
  have W : Window i n (n+1) t := ⟨by cases i; simp; exact fun _ ↦ hn,Or.inr ht,ht'.le,hn'⟩
  have he : leftEdge i n = n := by
    cases i
    · exact max_eq_right hn
    · rfl
  have H := W.shift hh
  rwa [he] at H

theorem wide_window {n : ℕ} {u : ℝ} (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1))
    (hu : t-1-25/1000 ≤ u) (hu' : u ≤ t-1+25/1000) :
    Window (!i) (n-410) (n+11-400) u := by
  refine ⟨?_,?_,?_,by omega⟩
  · cases i
    · change 800 ≤ n at hn
      intro; omega
    · simp
  · rcases le_or_gt n 410 with h|h
    · exact Or.inl (by omega)
    · right
      unfold grid at ht ⊢
      rw [Nat.cast_sub h.le]
      push_cast
      linarith only [ht,hu]
  · unfold grid at ht' ⊢
    have hl : ((n:ℝ)+11)-400 ≤ ((n+11-400:ℕ):ℝ) := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (by omega : n+11 ≤ (n+11-400)+400)
    push_cast at ht'
    linarith only [ht',hu',hl]

end
end Erdos708.ProductClock.Moment
