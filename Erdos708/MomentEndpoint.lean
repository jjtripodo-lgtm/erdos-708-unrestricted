module
public import Erdos708.MomentAssembly
public import Erdos708.DeepMind4388Asymptotic
public import Erdos708.BuchstabExistence
public import Erdos708.VActual

@[expose] public section


set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim Erdos708.Buchstab Erdos708.Elementary Erdos708.FC4388Draft Filter
open scoped Asymptotics
noncomputable section

/-- Remaining numerical inputs only. No statement on covering or interval sieving
is a premise. The functions E and K are shared by the schedule and count bounds. -/
structure NumericalInputs (κ : ℝ) (E K : ℕ → ℝ) : Prop where
  logs : Recip.LocalLogs Real.log
  euler : EulerValue κ
  normalize : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh
  counts : Counts Real.log E
  schedule : Schedule Real.log κ E K

namespace NumericalInputs
variable {κ : ℝ} {E K : ℕ → ℝ}

theorem sieve (H : NumericalInputs κ E K) : Double.Problem.RoughComparison := by
  obtain ⟨g,f,B⟩ := DelayBuild.exists_equations κ
  exact rough_from_schedule H.logs.real H.logs H.counts H.schedule
    (Equations.profiles B H.euler H.normalize) H.normalize

theorem signed (H : NumericalInputs κ E K) (A : Finset ℕ) (z : ℤ) (W : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) :
    ∃ B ⊆ Finset.Ico z (z+(W:ℤ)), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b :=
  Double.factorTwo_of_comparisons H.sieve Double.canonical_color_comparison A z W hA

theorem two_n (H : NumericalInputs κ E K) : ∀ n : ℕ, Erdos708.g n ≤ 2*n :=
  formalConjectures_two_n_of_sieve H.sieve

theorem main (H : NumericalInputs κ E K) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, (Erdos708.g n:ℝ) ≤ (2+ε)*n :=
  formalConjectures_main_of_sieve H.sieve

theorem minimum (H : NumericalInputs κ E K) : IsMinCoveringSize Erdos708.g :=
  g_isMinCoveringSize_of_sieve H.sieve

theorem parts_i (H : NumericalInputs κ E K) :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g →
    ∃ F : ℕ → ℝ, F =o[atTop] (fun _ => (1 : ℝ)) ∧
      ∀ n, (g n : ℝ) ≤ (2 + F n) * n :=
  parts_i_of_sieve H.sieve

theorem parts_ii (H : NumericalInputs κ E K) :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g → ∀ n, g n ≤ 2*n :=
  parts_ii_of_sieve H.sieve


end NumericalInputs
end
end Erdos708.ProductClock.Moment
