module
public import Erdos708.OccupiedSeedCapRepair

@[expose] public section


set_option warningAsError true

namespace Erdos708.PendingProduct

open Finset Erdos708.OccupiedSeedCapRepair

/-- The direct formal interface from the explicit per-prime pending budget to
the prior proved minimum seed extension. No existence of a dense-prime paint
or its matching menus is presumed by this result. -/
theorem signedPrimeBudget_le_of_caps (A : Finset ℕ) (S : Finset ℤ)
    (p b : ℕ)
    (h : ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) S t + b * t) :
    signedPrimeBudget A S p ≤ b := by
  rw [signedPrimeBudget, minimumBudget, Finset.sup_le_iff]
  intro t ht
  have hcap := h t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
  by_cases hz : t = 0
  · simp [hz]
  · rw [Nat.div_le_iff_le_mul_add_pred (Nat.pos_of_ne_zero hz), Nat.mul_comm t b]
    omega

/-- Repair the literal occupied seed in at most the sum of the pending
allowances, under the finite valuation caps which the matching charges supply. -/
theorem exists_signed_product_of_pending (A : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W : ℕ) (pending : ℕ → ℕ) (hW : M ≤ W)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M) (hS : S ⊆ signedSites L W)
    (h : ∀ p ∈ (∏ x ∈ A, x).primeFactors, ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) S t + pending p * t) :
    ∃ T ⊆ signedSites L W \ S,
      T.card ≤ ∑ p ∈ (∏ x ∈ A, x).primeFactors, pending p ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ S ∪ T, y := by
  obtain ⟨T, hT, hcard, hdiv⟩ := exists_signed_product_repair A S L M W hW hA hS
  exact ⟨T, hT, hcard.trans (Finset.sum_le_sum
    (fun p hp ↦ signedPrimeBudget_le_of_caps A S p (pending p) (h p hp))), hdiv⟩


end Erdos708.PendingProduct
