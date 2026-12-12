module
public import Erdos708.DeepMind4388Bridge
public import Mathlib.Analysis.Asymptotics.Arith
public import Mathlib.Tactic.NormNum

@[expose] public section


set_option warningAsError true

namespace Erdos708.FC4388Draft
open Filter
open scoped Asymptotics

/-- Exact `erdos_708.parts.i` conclusion in the #4388 formulation.
The zero error function suffices once the uniform theorem is available. -/
theorem parts_i_of_sieve (hrough : Double.Problem.RoughComparison) :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g →
    ∃ E : ℕ → ℝ, E =o[atTop] (fun _ => (1 : ℝ)) ∧
      ∀ n, (g n : ℝ) ≤ (2 + E n) * n := by
  intro g hg
  refine ⟨fun _ ↦ 0,Asymptotics.isLittleO_zero _ _,?_⟩
  intro n
  simp only [add_zero]
  exact_mod_cast parts_ii_of_sieve hrough g hg n

end Erdos708.FC4388Draft
