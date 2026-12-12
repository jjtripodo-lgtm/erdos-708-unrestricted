module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Finset
open scoped Classical
noncomputable section

/-- Inclusive prime sieve on the real half-open interval [t,t+T).
Its length need not be an integer, even off the initial grid. -/
def sift (p : ℕ) (t T : ℝ) : Finset ℤ :=
  (Ico ⌈t⌉ ⌈t+T⌉).filter (fun x ↦ ∀ q : ℕ, q.Prime → q ≤ p → ¬ (q : ℤ) ∣ x)

def count (p : ℕ) (t T : ℝ) : ℕ := (sift p t T).card

def error (V : ℝ) (p : ℕ) (t T : ℝ) : ℝ := V - count p t T / T

variable {p : ℕ}

theorem error_not_prime (hp : ¬p.Prime) (V t T : ℝ) :
    error V p t T = error V (p-1) t T := by
  have he : sift p t T = sift (p-1) t T := by
    ext x
    simp only [sift,mem_filter]
    refine and_congr_right (fun _ ↦ ⟨fun h q hq hl ↦ h _ hq (by omega),?_⟩)
    intro h q hq hl
    have hn : q ≠ p := fun he ↦ hp (he ▸ hq)
    exact h q hq (by omega)
  unfold error count
  rw [he]

theorem error_le (p : ℕ) (V t T : ℝ) (hT : 0 < T) : error V p t T ≤ V :=
  sub_le_self _ (by positivity)

theorem sift_step (hp : p.Prime) (t T : ℝ) :
    sift p t T = (sift (p-1) t T).filter (fun x ↦ ¬(p : ℤ) ∣ x) := by
  ext x
  simp only [sift,mem_filter]
  refine ⟨fun ⟨h,H⟩ ↦ ⟨⟨h,fun q hq hl ↦ H q hq (by omega)⟩,H p hp le_rfl⟩,?_⟩
  rintro ⟨⟨h,H⟩,hn⟩
  refine ⟨h,?_⟩
  intro q hq hl
  rcases hl.eq_or_lt with rfl|hl
  · exact hn
  · exact H q hq (by omega)

theorem sift_child (hp : p.Prime) (t T : ℝ) (x : ℤ) :
    x ∈ sift (p-1) (t/p) (T/p) ↔ (p:ℤ)*x ∈ sift (p-1) t T := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  simp only [sift,mem_filter,mem_Ico,Int.ceil_le,Int.lt_ceil,Int.cast_mul,Int.cast_natCast,
    ←add_div,div_le_iff₀ hpos,lt_div_iff₀ hpos,mul_comm (p:ℝ) (x:ℝ)]
  refine and_congr_right (fun _ ↦ ⟨?_,?_⟩)
  · intro h q hq hl hd
    rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      have := hp.pos
      omega
    · exact h q hq hl (Int.natCast_dvd.mpr hd)
  · intro h q hq hl hd
    exact h q hq hl (dvd_mul_of_dvd_right hd _)

theorem count_step (hp : p.Prime) (t T : ℝ) :
    count (p-1) t T = count (p-1) (t/p) (T/p) + count p t T := by
  unfold count
  rw [sift_step hp]
  have he : (sift (p-1) (t/p) (T/p)).card =
      ((sift (p-1) t T).filter (fun x ↦ (p : ℤ) ∣ x)).card := by
    refine card_bij (fun x _ ↦ (p:ℤ)*x) ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨(sift_child hp t T x).mp hx,dvd_mul_right _ _⟩
    · intro x _ y _ he
      exact mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) he
    · intro x hx
      obtain ⟨hx',y,rfl⟩ := mem_filter.mp hx
      exact ⟨y,(sift_child hp t T y).mpr hx',rfl⟩
  rw [he]
  exact (card_filter_add_card_filter_not (s := sift (p-1) t T) (fun x ↦ (p : ℤ) ∣ x)).symm

/-- Exact sign exchange. No endpoint error is inserted into the recursion. -/
theorem error_step (hp : p.Prime) (V t T : ℝ) (hT : 0 < T) :
    error (V - V / p) p t T =
      error V (p-1) t T + (-error V (p-1) (t/p) (T/p)) / p := by
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  unfold error
  rw [count_step hp, Nat.cast_add]
  field_simp
  ring


end
end Erdos708.ProductClock
