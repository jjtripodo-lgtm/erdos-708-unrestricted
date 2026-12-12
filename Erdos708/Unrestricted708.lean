module
public import Erdos708.StampActual
public import Erdos708.MomentConcrete
public import Erdos708.RampActualAnchor

@[expose] public section


set_option warningAsError true

/-! # Erdős Problem 708: the unrestricted factor-two bound

The original positive-window statement, a stronger signed-window version,
and both pending Formal Conjectures formulations. All numerical and analytic
inputs are instantiated by the finite certificates and the elementary bounds.
-/
namespace Erdos708.Unrestricted
open ArithmeticFunction Real Erdos708.Slim Erdos708.FloorKernels
open Erdos708.ElementaryRamp Erdos708.ProductClock.Moment
open Filter Erdos708.FC4388Draft
open scoped Asymptotics
noncomputable section

private theorem ramp :
    RampData vonMangoldt (Real.exp (-eulerMascheroniConstant))
      eulerMascheroniConstant finiteMoment := by
  obtain ⟨he,hf⟩ := actual_anchor (gamma_estimate actual_kappa)
  apply actual_ramp actual_kappa
  · rw [show (0.001:ℝ) = 1/1000 by norm_num] at he
    exact he
  · rw [show (-0.262:ℝ) = -262/1000 by norm_num,
      show (-0.259:ℝ) = -259/1000 by norm_num] at hf
    exact hf

private theorem certificate :
    NumericalInputs (Real.exp (-eulerMascheroniConstant))
      (Signed vonMangoldt eulerMascheroniConstant)
      (trajectory vonMangoldt eulerMascheroniConstant finiteMoment) :=
  Erdos708.Stamps.actual ramp

/-- The original assertion, including actual existence of the covering set. -/
theorem cover (n : ℕ) : Erdos708.HasCoveringSize n (2*n) :=
  by
  intro A hcard hA start
  simpa only [hcard] using Erdos708.formalConjectures_cover_of_sieve certificate.sieve A hA start

/-- The unrestricted bound for the least covering size. -/
theorem two_n (n : ℕ) : Erdos708.g n ≤ 2*n := certificate.two_n n

/-- The stronger signed-window statement. -/
theorem signed (A : Finset ℕ) (z : ℤ) (W : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) :
    ∃ B ⊆ Finset.Ico z (z+(W:ℤ)), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b :=
  certificate.signed A z W hA

/-- The exact eventual-inequality formulation of Formal Conjectures PR #8104. -/
theorem main :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, (Erdos708.g n:ℝ) ≤ (2+ε)*n :=
  certificate.main

/-- The exact two-part formulation of Formal Conjectures PR #4388, part (i). -/
theorem parts_i :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g →
    ∃ F : ℕ → ℝ, F =o[atTop] (fun _ => (1 : ℝ)) ∧
      ∀ n, (g n : ℝ) ≤ (2 + F n) * n :=
  certificate.parts_i

/-- The exact two-part formulation of Formal Conjectures PR #4388, part (ii). -/
theorem parts_ii :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g → ∀ n, g n ≤ 2*n :=
  certificate.parts_ii


end
end Erdos708.Unrestricted
