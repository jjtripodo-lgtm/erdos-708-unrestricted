module
public import Erdos708.VCore

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}


/-- The finite product estimates needed at small *prime* endpoints.
The lower bound at 599 seeds a monotone continuation through 600. -/
structure SmallProducts (κ : ℝ) (L : ℝ → ℝ) : Prop where
  hi : ∀ p : ℕ, p.Prime → 41 ≤ p → p ≤ 600 → density p / κ * L p ≤ 1
  lo : ∀ p : ℕ, p.Prime → 41 ≤ p → p ≤ 600 →
    1 - 1/(L p)^2 ≤ density p / κ * L p
  last : 1 - 1/(2*(L 599)^2) ≤ density 599 / κ * L 599

/-- Logarithms at the few cutovers. -/
structure Marks (L : ℝ → ℝ) : Prop where
  l41 : 3 ≤ L 41
  l599 : 6 ≤ L 599
  l300 : L 300 ≤ 57/10 + 1/100
  l600 : L 600 ≤ 32/5
  l30000 : 103/10 ≤ L 30000 ∧ L 30000 ≤ 11

theorem after_prime (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ density n = density (p-1) := by
  have h : ∃ p : ℕ, n+1 ≤ p ∧ p.Prime := Nat.exists_infinite_primes (n+1)
  let p := Nat.find h
  have hh : n+1 ≤ p ∧ p.Prime := Nat.find_spec h
  refine ⟨p,hh.2,hh.1,?_⟩
  have he : ∀ m : ℕ, n ≤ m → m < p → density n = density m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro; rfl
    | succ m hm ih =>
      intro hl
      have hn : ¬ (m+1).Prime := fun hp ↦ Nat.find_min h hl ⟨by omega,hp⟩
      rw [density,ite_eq_right hn]
      exact ih (by omega)
  exact he _ (by omega) (by omega)

theorem mass_identity (D : LogRules L) (hk : 0 < κ) (hx : 0 < x) (n : ℕ) :
    mass L n = L x - L κ - L (density n / κ * x) := by
  rw [D.mul (div_pos (density_pos n) hk) hx,D.div (density_pos n) hk,mass]
  ring

theorem mass_min (D : LogRules L) (hk : 0 < κ) (hx : 0 < x)
    (hu : density n / κ * x ≤ 1 + a) : L x - L κ - a ≤ mass L n := by
  have h := D.tangent (x:=1) (by norm_num) (mul_pos (div_pos (density_pos n) hk) hx)
  rw [one D,div_one] at h
  rw [mass_identity D hk hx]
  linarith only [h,hu]

theorem mass_max (D : LogRules L) (hk : 0 < κ) (hx : 0 < x)
    (hu : 1-a ≤ density n / κ * x) (ha : a < 1) :
    mass L n ≤ L x - L κ + (1/(1-a)-1) := by
  have h := D.tangent (mul_pos (div_pos (density_pos n) hk) hx) (y:=1) (by norm_num)
  rw [one D] at h
  have hl := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (sub_pos.mpr ha) hu
  rw [mass_identity D hk hx]
  linarith only [h,hl]

theorem clock_hi (D : LogRules L) (E : Compact.Estimates κ L)
    (hn : 600 ≤ n) : density n / κ * L n ≤ 1 + 1/(2*(L n)^2) := by
  obtain ⟨p,hp,hl,he⟩ := after_prime n
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hL := D.mono (show 0 < (n:ℝ) by linarith) (show (n:ℝ) ≤ p by exact_mod_cast hl.le)
  have hx := D.pos _ hn1
  have hk := E.pos
  have hv := density_pos (p-1)
  rw [he]
  exact (mul_le_mul_of_nonneg_left hL (by positivity)).trans
    ((E.upper _ (by omega) hp).trans (by gcongr))


end
end Erdos708.ProductClock.Recip

