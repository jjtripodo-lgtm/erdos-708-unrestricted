module
public import Mathlib.Algebra.BigOperators.Ring.Finset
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

/-- Delay at level m. The initial value a₀ is determined separately. -/
def Law (m : ℕ) (a : ℕ → ℝ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ, (n:ℝ) * a n = ∑ j ∈ range (n-m), a j

theorem Law.abs_le_one {m : ℕ} {a : ℕ → ℝ} (ha : Law m a) (n : ℕ) : |a n| ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn, ha.1]
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, ha.2, mul_one]
    apply (abs_sum_le_sum_abs _ _).trans
    have h : ∀ j ∈ range (n-m), |a j| ≤ 1 :=
      fun j hj => ih j (lt_of_lt_of_le (mem_range.mp hj) (Nat.sub_le n m))
    apply (sum_le_sum h).trans
    simp

/-- A delayed sequence with zero fill. -/
def shift (a : ℕ → ℝ) (d n : ℕ) : ℝ := if d ≤ n then a (n-d) else 0

theorem sum_shift (a : ℕ → ℝ) (d n : ℕ) :
    ∑ i ∈ range n, shift a d i = ∑ i ∈ range (n-d), a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : d ≤ n
    · rw [show n+1-d = n-d+1 by omega, sum_range_succ, shift, ite_eq_left h]
    · rw [show n+1-d = 0 by omega, show n-d = 0 by omega, shift, ite_eq_right h, add_zero]

theorem shift_law {m : ℕ} {a : ℕ → ℝ} (ha : Law m a) (d n : ℕ) :
    (n:ℝ) * shift a d n = (∑ i ∈ range (n-(m+1)), shift a d i) +
      shift a (d+(m+1)) n + (d:ℝ)*shift a d n := by
  rw [sum_shift, show n-(m+1)-d = n-d-(m+1) by omega]
  by_cases h : d ≤ n
  · rw [shift, ite_eq_left h, ← sub_eq_iff_eq_add, ← sub_mul, ← Nat.cast_sub h, ha.2]
    by_cases h1 : d+(m+1) ≤ n
    · rw [shift, ite_eq_left h1, show n-d-m = n-(d+(m+1))+1 by omega,
          show n-d-(m+1)= n-(d+(m+1)) by omega, sum_range_succ]
    · rw [shift, ite_eq_right h1, show n-d-m = 0 by omega, show n-d-(m+1)=0 by omega, add_zero]
  · simp [shift, h, show ¬d+(m+1) ≤ n by omega, show n-d = 0 by omega]

def coeff (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => - coeff m k / ((m:ℝ) * ((k:ℝ)+1))

theorem coeff_succ {m : ℕ} (hm : 0 < m) (k : ℕ) :
    coeff m (k+1) * ((m*(k+1):ℕ):ℝ) = -coeff m k := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  rw [coeff]
  push_cast
  exact div_mul_cancel₀ _ (by positivity)

def conv (m : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), coeff m k * shift a (m*k) n

theorem conv_fixed {m : ℕ} (hm : 0 < m) (a : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) :
    conv m a i = ∑ k ∈ range (n+1), coeff m k * shift a (m*k) i := by
  unfold conv
  apply sum_subset (range_mono (Nat.succ_le_succ hi))
  intro k _ hk
  have hk' : i < m*k :=
    lt_of_lt_of_le (by simp only [mem_range,not_lt] at hk; omega : i < k) (Nat.le_mul_of_pos_left _ hm)
  simp [shift, not_le.mpr hk']

theorem conv_cancel {m : ℕ} (hm : 0 < m) (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), coeff m k *
      (shift a (m*k+m) n + ((m*k:ℕ):ℝ) * shift a (m*k) n) = 0 := by
  let R := fun k : ℕ => coeff m k * ((m*k:ℕ):ℝ) * shift a (m*k) n
  have hr : ∀ k : ℕ, coeff m k *
      (shift a (m*k+m) n + ((m*k:ℕ):ℝ) * shift a (m*k) n) = -(R (k+1) - R k) := by
    intro k
    unfold R
    rw [coeff_succ hm, Nat.mul_succ]
    ring
  simp_rw [hr]
  rw [sum_neg_distrib, sum_range_sub]
  have hl : n < m*(n+1) := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hm)
  simp [R, shift, not_le.mpr hl]

theorem conv_law {m : ℕ} {a : ℕ → ℝ} (ha : Law m a) : Law (m+1) (conv (m+1) a) := by
  constructor
  · simp [conv, coeff, shift, ha.1]
  intro n
  have hs : (∑ i ∈ range (n-(m+1)), conv (m+1) a i) =
      ∑ i ∈ range (n-(m+1)), ∑ k ∈ range (n+1), coeff (m+1) k * shift a ((m+1)*k) i := by
    apply sum_congr rfl
    intro i hi
    exact conv_fixed (Nat.succ_pos _) a ((mem_range.mp hi).le.trans (Nat.sub_le _ _))
  rw [hs, sum_comm, conv, mul_sum]
  conv_rhs => rw [← add_zero (∑ k ∈ range (n+1), _), ← conv_cancel (Nat.succ_pos m) a n,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum, mul_left_comm, shift_law ha]
  ring

def family : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | m+1 => conv (m+1) (family m)

theorem family_law (m : ℕ) : Law m (family m) := by
  induction m with
  | zero => constructor <;> simp [family]
  | succ m ih => exact conv_law ih

end
end Erdos708.Buchstab
