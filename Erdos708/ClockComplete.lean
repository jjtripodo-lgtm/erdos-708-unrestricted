module
public import Erdos708.BuchstabChord
public import Erdos708.SlimLift
public import Erdos708.ClockTrap
public import Erdos708.ClockProfiles
public import Erdos708.ClockTerminal

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Erdos708.Slim Erdos708.Buchstab
noncomputable section

/-- The entire analytic interface required for the compact clock.
This records the derived data, not an additional sieve assumption. -/
structure KernelProfiles (g f : ℝ → ℝ) (κ : ℝ) : Prop where
  delay : Delay g f
  initial : ∀ t : ℝ, t < 2 → g t = κ
  grid : GridBounds g f
  minus : Compact.Profiles g f correction 2
  plus : Compact.Profiles f g correction (19/20)
  terminal : Compact.Terminal g f correction κ

namespace Equations
variable {g f : ℝ → ℝ} {κ : ℝ}

theorem enclosure (P : Equations g f κ) (hc : EulerValue κ)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) : GridBounds g f := by
  have hd := P.delay hc
  have m : Midpoints g f := fun i _ _ ha hab hcell ↦ P.midpoint hc i ha hab hcell
  refine gridBounds_of_ladder hk ?_ ?_ ?_ ?_
    (hd.trapezoid P.step m false) (hd.trapezoid P.step m true)
  · intro n hn
    apply P.lower
    have hn' : (n:ℝ) ≤ 800 := by exact_mod_cast hn
    linarith only [hn']
  · intro n hn hu
    have hn' : 380 ≤ (n:ℝ) := by exact_mod_cast hn
    have hu' : (n:ℝ) ≤ 800 := by exact_mod_cast hu
    have h1 := P.upper ((n:ℝ)/400) (by linarith) (by linarith)
    unfold knot
    rw [show 800/(n:ℝ) = 2/((n:ℝ)/400) by ring]
    linarith only [h1]
  · exact fun n _ ↦ (hd.lower_pos _).le
  · intro n hn _
    have hn' : 380 ≤ (n:ℝ) := by exact_mod_cast hn
    exact (hd.upper_pos _ (by linarith only [hn'])).le

/-- All compensation, terminal, correcting-profile and mesh inequalities
follow from the delay secants and Euler constant data. No trapezoid,
finite table, differential slack or tail inequality is assumed. -/
theorem profiles (P : Equations g f κ) (hc : EulerValue κ)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) : KernelProfiles g f κ := by
  have D := P.delay hc
  have B := P.enclosure hc hk
  refine ⟨D, fun t ht ↦ P.lower t ht.le, B, compact_profiles D B false,
    compact_profiles D B true, ?_⟩
  rw [← P.lower 2 le_rfl] at hk ⊢
  exact D.compact_terminal B hk.1 hk.2

end Equations
end
end Erdos708.ProductClock
