module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic

@[expose] public section

set_option warningAsError true

namespace Erdos708.Buchstab
open Finset
noncomputable section

/-- Primitive of ω on [1,∞) from the integrated delay equation. -/
def prim (w : ℝ → ℝ) (x : ℝ) : ℝ := (x+1)*w (x+1) - 1

/-- The initial values, variation control and mean-value comparison. -/
structure Control (w V : ℝ → ℝ) : Prop where
  initial : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → t*w t = 1
  bounded : ∀ t : ℝ, 1 ≤ t → |w t| ≤ 1
  nonneg : ∀ t : ℝ, 1 ≤ t → 0 ≤ V t
  budget : ∀ t : ℝ, 1 ≤ t → V t ≤ 1
  varies : ∀ u v : ℝ, 1 ≤ u → u ≤ v → |w u - w v| ≤ V v - V u
  secant : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
    ∃ z : ℝ, u ≤ z ∧ z ≤ v ∧ prim w v - prim w u = (v-u)*w z

def grid (m n : ℕ) : ℝ := 1 + (n:ℝ) / (m:ℝ)

theorem grid_ge {m n : ℕ} : 1 ≤ grid m n := by
  unfold grid
  apply le_add_of_nonneg_right
  positivity

theorem grid_step {m n : ℕ} (hm : 0 < m) :
    (m:ℝ)*(grid m (n+1) - grid m n) = 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold grid
  push_cast
  field_simp
  ring

theorem grid_mono {m n : ℕ} : grid m n ≤ grid m (n+1) := by
  unfold grid
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.le_succ n

theorem quadrature {w V : ℝ → ℝ} (cw : Control w V)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    |(m:ℝ) * prim w (grid m n) - ∑ j ∈ range n, w (grid m (j+1))| ≤
      V (grid m n) := by
  induction n with
  | zero =>
    have hp : prim w (grid m 0) = 0 := by
      have h := cw.initial 2 (by norm_num) le_rfl
      norm_num [grid, prim]
      linarith
    simpa [hp] using cw.nonneg (grid m 0) grid_ge
  | succ n ih =>
    obtain ⟨z,hz,hz',he⟩ := cw.secant (grid m n) (grid m (n+1)) grid_ge grid_mono
    have hv := cw.varies z (grid m (n+1)) (grid_ge.trans hz) hz'
    have hv' := cw.varies (grid m n) z grid_ge hz
    have hv0 := abs_nonneg (w (grid m n) - w z)
    have hc : (m:ℝ) * prim w (grid m (n+1)) = (m:ℝ) * prim w (grid m n) + w z := by
      rw [← sub_eq_iff_eq_add', ← mul_sub, he, ← mul_assoc, grid_step hm, one_mul]
    rw [sum_range_succ, hc, add_sub_add_comm]
    apply (abs_add_le _ _).trans
    linarith

theorem quadrature_skip {w V : ℝ → ℝ} (cw : Control w V)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    |(m:ℝ) * prim w (grid m (n+1)) - ∑ j ∈ range n, w (grid m (j+1))| ≤ 2 := by
  have h := (quadrature cw hm (n+1)).trans (cw.budget _ grid_ge)
  rw [sum_range_succ, ← sub_sub] at h
  have hh := abs_add_le ((m:ℝ) * prim w (grid m (n+1)) -
    ∑ j ∈ range n, w (grid m (j+1)) - w (grid m (n+1))) (w (grid m (n+1)))
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add h (cw.bounded _ grid_ge) |>.trans (by norm_num))

/-- Scaled sequence b_n = m a_(m+n+1), with m ≥ 1 and n starting at zero. -/
def Recurrence (m : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ n, (m:ℝ) * grid m (n+1) * b n = (m:ℝ) + ∑ j ∈ range (n-m), b j

theorem consistency {w V : ℝ → ℝ} (cw : Control w V)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    |(m:ℝ) * grid m (n+1) * w (grid m (n+1)) -
        ((m:ℝ) + ∑ j ∈ range (n-m), w (grid m (j+1)))| ≤
      if n < m then 0 else 2 := by
  have hr : (0:ℝ) < m := by exact_mod_cast hm
  split
  next hn =>
    have ht : grid m (n+1) ≤ 2 := by
      have hs : ((n+1:ℕ):ℝ) / m ≤ 1 :=
        (div_le_one hr).mpr (by exact_mod_cast hn)
      unfold grid
      linarith
    rw [mul_assoc, cw.initial _ grid_ge ht, Nat.sub_eq_zero_of_le hn.le]
    simp
  next hn =>
    have hs : grid m (n-m+1) + 1 = grid m (n+1) := by
      unfold grid
      rw [Nat.cast_add, Nat.cast_sub (le_of_not_gt hn)]
      push_cast
      field_simp
      ring
    have h := quadrature_skip cw hm (n-m)
    unfold prim at h
    rw [hs, mul_sub, mul_one, ← mul_assoc, sub_sub] at h
    exact h

/-- Uniform for the entire unbounded grid, including the final omitted point. -/
theorem uniform_mesh {w V : ℝ → ℝ} (cw : Control w V)
    {m : ℕ} (hm : 0 < m) {b : ℕ → ℝ} (hb : Recurrence m b) (n : ℕ) :
    |b n - w (grid m (n+1))| ≤ 1 / (m:ℝ) := by
  have hr : (0:ℝ) < m := by exact_mod_cast hm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hdiff : |(∑ j ∈ range (n-m), b j) - ∑ j ∈ range (n-m), w (grid m (j+1))| ≤
        ((n-m:ℕ):ℝ) * (1/(m:ℝ)) := by
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      have ha : ∀ j ∈ range (n-m), |b j - w (grid m (j+1))| ≤ 1 / (m:ℝ) :=
        fun j hj => ih j (lt_of_lt_of_le (mem_range.mp hj) (Nat.sub_le n m))
      simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum ha
    have hc := consistency cw hm n
    have hg : 0 < (m:ℝ) * grid m (n+1) := mul_pos hr (lt_of_lt_of_le zero_lt_one grid_ge)
    apply le_of_mul_le_mul_left _ hg
    rw [← abs_of_pos hg, ← abs_mul, abs_of_pos hg, mul_sub, hb n]
    apply (abs_sub_le _ ((m:ℝ) + ∑ j ∈ range (n-m), w (grid m (j+1))) _).trans
    rw [add_sub_add_left_eq_sub, abs_sub_comm ((m:ℝ) + _)]
    apply (add_le_add hdiff hc).trans
    split
    next hn =>
      rw [Nat.sub_eq_zero_of_le hn.le]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact mul_nonneg hg.le (by positivity)
    next hn =>
      rw [Nat.cast_sub (le_of_not_gt hn)]
      unfold grid
      push_cast
      field_simp
      linarith

end
end Erdos708.Buchstab

