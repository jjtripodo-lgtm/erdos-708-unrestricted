module
public import Erdos708.DoubleCanonical
public import Erdos708.DoubleColor
public import Erdos708.DoubleCover
public import Erdos708.DoublePrefix
public import Erdos708.BlockTarget

@[expose] public section


set_option warningAsError true

namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner

/-- The exact integer product conclusion, reduced to two explicit
one-dimensional sieve comparisons with no placement inputs. -/
theorem factorTwo_of_comparisons (hrough : Problem.RoughComparison)
    (hcolor : Problem.ColorComparison primeColor)
    (A : Finset ℕ) (z : ℤ) (W : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) :
    ∃ B ⊆ Finset.Ico z (z+(W:ℤ)), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  let P := Problem.canonical A primeColor (fun a ha ↦ (hA a ha).1)
  have hsub : P.R ⊆ A := highRows_subset A
  have hlow : ∀ a ∈ A \ P.R, a.primeFactors.card ≤ 2 :=
    fun _ ha ↦ not_high_rank ha
  have hW : ∀ a ∈ P.R, a ≤ W := fun a ha ↦ (hA a (hsub ha)).2
  obtain ⟨B,hB,hcard,_,hdiv⟩ := Problem.cover hA hsub hlow
    (Problem.fullQuota_of_rough hrough hW z) (Problem.ownerQuota_of_color hcolor hW z)
  exact ⟨B,hB,hcard,hdiv⟩

/-- The original Erdős–Surányi interval length is the largest of the
distinct input labels. The hypotheses are exactly the two displayed
sieve inputs, not any restriction on the arithmetic structure of A. -/
theorem erdos708_of_comparisons (hrough : Problem.RoughComparison)
    (hcolor : Problem.ColorComparison primeColor)
    (A : Finset ℕ) (h : A.Nonempty) (hA : ∀ a ∈ A, 2 ≤ a) (z : ℤ) :
    ∃ B ⊆ Finset.Ico z (z+(A.max' h:ℤ)), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  apply factorTwo_of_comparisons hrough hcolor
  intro a ha
  exact ⟨by have := hA a ha; omega,le_max' A a ha⟩


end Erdos708.Double
