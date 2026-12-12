module
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Erdos708.MangoldtMass

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


open ArithmeticFunction

theorem mangoldt_mass : MassBound vonMangoldt 1.4 :=
  mass_of_divisors (fun _ ↦ vonMangoldt_nonneg) (fun _ _ ↦ vonMangoldt_sum)

theorem mangoldt_real : Elementary vonMangoldt Real.log :=
  real_elementary (fun _ ↦ vonMangoldt_nonneg) (fun _ _ ↦ vonMangoldt_sum) mangoldt_mass

theorem mangoldt_floor {γ X : ℝ} (C : FloorCertificate Real.log γ) (hx : 250000 ≤ X) :
    |E vonMangoldt X (Real.log X) γ| ≤ 0.11 ∧
    (-0.292 ≤ tail Real.log 250000 - F vonMangoldt (fun n ↦ Real.log n) X (Real.log X) γ ∧
      tail Real.log 250000 - F vonMangoldt (fun n ↦ Real.log n) X (Real.log X) γ ≤ -0.231) ∧
    (0.916*X ≤ ∑ n ∈ rows X, vonMangoldt n ∧ (∑ n ∈ rows X, vonMangoldt n) ≤ 1.081*X) :=
  elementary_signed_bounds C mangoldt_real hx


end
end Erdos708.FloorKernels

