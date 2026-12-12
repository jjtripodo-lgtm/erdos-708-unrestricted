module
public import Erdos708.ClockCount
public import Erdos708.ClockChain
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock

open Finset
noncomputable section

def density : ℕ → ℝ
  | 0 => 1
  | n+1 => if (n+1).Prime then density n - density n/(↑(n+1:ℕ):ℝ) else density n

theorem density_prod (n : ℕ) :
    density n = ∏ p ∈ (range (n+1)).filter Nat.Prime, (1 - 1/(p:ℝ)) := by
  induction n with
  | zero => simp [density,filter_singleton,Nat.not_prime_zero]
  | succ n ih =>
    rw [density,range_add_one]
    by_cases hp : (n+1).Prime
    · rw [ite_eq_left hp,filter_insert,ite_eq_left hp,prod_insert,← ih]
      · ring
      · simp
    · simp [filter_insert,hp,ih]

theorem density_pos (n : ℕ) : 0 < density n := by
  induction n with
  | zero => simp [density]
  | succ n ih =>
    rw [density]
    split
    · rename_i hp
      exact sub_pos.mpr (div_lt_self ih (by exact_mod_cast hp.one_lt))
    · exact ih

/-- Per-prime external estimates only; the reciprocal clock update
and the signed sieve transition are exact and derived below. -/
structure Estimates (κ : ℝ) (log : ℝ → ℝ) : Prop where
  pos : 0 < κ
  large : ∀ p : ℕ, 10000 < p → p.Prime → 92/10 < log p
  upper : ∀ p : ℕ, 10000 < p → p.Prime →
    (density (p-1)/κ)*log p ≤ 1 + 1/(2*(log p)^2)
  lower : ∀ p : ℕ, 10000 < p → p.Prime →
    1 - 1/(2*(log p)^2) ≤ (density p/κ)*log p

variable {κ : ℝ} {g f h L log : ℝ → ℝ}

theorem Estimates.step (E : Estimates κ log) {n : ℕ} (hn : 10000 ≤ n)
    (hp : (n+1).Prime) :
    PrimeStep (density (n+1)/κ) (density n/κ) (log (n+1:ℕ)) (n+1:ℕ) := by
  have hl : 10000 < n+1 := by omega
  refine ⟨by exact_mod_cast hl,E.large _ hl hp,div_pos (density_pos n) E.pos,?_,
    E.upper _ hl hp,E.lower _ hl hp⟩
  rw [density,ite_eq_left hp]
  ring

/-- Propagate the finite-start envelope to every larger cutoff, for
the actual inclusive signed survivor counts at every real length. -/
theorem sieve_chain (E : Estimates κ log)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ)
    (base : SignedBound g f h L (density 10000 / κ) (error (density 10000) 10000))
    (log_step : ∀ p : ℕ, 10000 < p → p.Prime → ∀ T : ℝ, 0 < T →
      L (T/p) = L T - log p)
    {N : ℕ} (hn : 10000 ≤ N) :
    SignedBound g f h L (density N / κ) (error (density N) N) := by
  refine SignedBound.chain (z := fun n ↦ density n / κ) (err := fun n ↦ error (density n) n)
    D A init base ?_ ?_ hn
  · intro n _ r T hT
    rw [div_mul_cancel₀ _ E.pos.ne']
    exact error_le _ _ _ _ hT
  intro n hn
  by_cases hp : (n+1).Prime
  · right
    refine ⟨_,_,E.step hn hp,?_, log_step _ (by omega) hp⟩
    intro r T hT
    rw [density,ite_eq_left hp]
    exact error_step hp _ _ _ hT
  left
  rw [density,ite_eq_right hp]
  refine ⟨rfl,?_⟩
  funext r T
  exact error_not_prime hp _ _ _

end
end Erdos708.ProductClock
