module
public import Erdos708.DoubleOriginal
public import Erdos708.DoublePairedColor
public import Erdos708.PDisc

@[expose] public section


set_option warningAsError true

namespace Erdos708.Double
open Finset

/-- The alternating-color owner quota has no remaining analytic premise. -/
theorem canonical_color_comparison : Problem.ColorComparison primeColor := by
  intro c t p N z ht hp hpp
  exact PDisc.exact primeColor paired_color c t p N z ht hp hpp

/-- Original unrestricted conclusion, assuming only the ordinary inclusive
rough-interval sieve comparison. Exact owner depth, coloring, collisions,
global allocation, arbitrary phases and the integer product are checked
by the kernel, not assumed. -/
theorem erdos708_of_sieve (hrough : Problem.RoughComparison)
    (A : Finset ℕ) (h : A.Nonempty) (hA : ∀ a ∈ A, 2 ≤ a) (z : ℤ) :
    ∃ B ⊆ Finset.Ico z (z+(A.max' h:ℤ)), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b :=
  erdos708_of_comparisons hrough canonical_color_comparison A h hA z


end Erdos708.Double
