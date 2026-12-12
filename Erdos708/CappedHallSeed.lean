module
public import Mathlib.Combinatorics.Hall.Finite
public import Erdos708.PendingProduct

@[expose] public section


set_option warningAsError true

namespace Erdos708.CappedHallSeed

open Finset

/-- One literal hard-request representative per request, avoiding both
reserved sites. The assumed inequalities concern only sets of cofactor
types, as in the K150 checker; individual repeated types cost their
actual multiplicity. This does not import or certify the checker. -/
theorem matching {Q D X : Type} [Fintype Q] [DecidableEq D] [DecidableEq X]
    (typeOf : Q → D) (bank : D → Finset X) (mult : D → ℕ)
    (R : Finset X) (cap : ℕ)
    (hq : Fintype.card Q ≤ cap) (hR : R.card = 2)
    (hcnt : ∀ d, ((Finset.univ : Finset Q).filter (fun q ↦ typeOf q = d)).card ≤ mult d)
    (hHall : ∀ S : Finset D, S.Nonempty →
      2 + min cap (∑ d ∈ S, mult d) ≤ (S.biUnion bank).card) :
    ∃ f : Q → X, Function.Injective f ∧ ∀ q, f q ∈ bank (typeOf q) \ R := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun q : Q ↦ bank (typeOf q) \ R)).mp
  intro U
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp
  let S := U.image typeOf
  have hS : S.Nonempty := hU.image _
  have hUc : U.card ≤ cap :=
    (Finset.card_le_univ U).trans hq
  have hUm : U.card ≤ ∑ d ∈ S, mult d := by
    rw [Finset.card_eq_sum_card_image typeOf U]
    apply Finset.sum_le_sum
    intro d hd
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U))).trans (hcnt d)
  have hineq := hHall S hS
  have hdiff := Finset.le_card_sdiff R (S.biUnion bank)
  have hsub : (S.biUnion bank) \ R ⊆ U.biUnion (fun q ↦ bank (typeOf q) \ R) := by
    intro x hx
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨d, hd, hxd⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_biUnion.mpr ⟨q, hq', Finset.mem_sdiff.mpr ⟨hxd, hn⟩⟩
  have hc := Finset.card_le_card hsub
  have hmin := le_min hUc hUm
  omega

end Erdos708.CappedHallSeed
