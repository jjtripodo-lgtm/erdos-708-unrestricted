module
public import Erdos708.ClockSieve
public import Erdos708.SlimClockChain

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Compact
noncomputable section

/-- Per-prime external estimates only; the reciprocal clock update
and the signed sieve transition are exact and derived below. -/
structure Estimates (κ : ℝ) (log : ℝ → ℝ) : Prop where
  pos : 0 < κ
  large : ∀ p : ℕ, 600 < p → p.Prime → 639/100 < log p
  upper : ∀ p : ℕ, 600 < p → p.Prime →
    (density (p-1)/κ)*log p ≤ 1 + 1/(2*(log p)^2)
  lower : ∀ p : ℕ, 600 < p → p.Prime →
    1 - 1/(2*(log p)^2) ≤ (density p/κ)*log p

variable {κ : ℝ} {g f h L log : ℝ → ℝ}

theorem Estimates.step (E : Estimates κ log) {n : ℕ} (hn : 600 ≤ n)
    (hp : (n+1).Prime) :
    PrimeStep (density (n+1)/κ) (density n/κ) (log (n+1:ℕ)) (n+1:ℕ) := by
  have hl : 600 < n+1 := by omega
  refine ⟨by exact_mod_cast hl,E.large _ hl hp,div_pos (density_pos n) E.pos,?_,
    E.upper _ hl hp,E.lower _ hl hp⟩
  rw [density,ite_eq_left hp]
  ring

/-- Propagate the finite-start envelope to every larger cutoff, for
the actual inclusive signed survivor counts at every real length. -/
theorem sieve_chain (E : Estimates κ log)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ)
    (base : SignedBound g f h L (density 600 / κ) (error (density 600) 600))
    (log_step : ∀ p : ℕ, 600 < p → p.Prime → ∀ T : ℝ, 0 < T →
      L (T/p) = L T - log p)
    {N : ℕ} (hn : 600 ≤ N) :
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
end Erdos708.ProductClock.Compact
