module
public import Erdos708.DensityLoss

@[expose] public section

set_option warningAsError true
namespace Erdos708.Density
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.ShortBlock

def cost (A : Finset ℕ) (V : Finset ℤ) := V.card + ∑ p ∈ primes A, loss A V p

theorem product (A : Finset ℕ) (V : Finset ℤ) (z : ℤ) (W : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) (hv : V ⊆ signedSites z W)
    (h : ∀ p ∈ primes A, Paid A V p) :
    ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ V, y := by
  have hh : ∀ p ∈ primes A, ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) V t + 0*t := by
    intro p hp t ht
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hl : ∀ j : ℕ, 0 < j → j ≤ sourceDepth A p →
        (A.filter (fun x ↦ j ≤ x.factorization p)).card ≤
        (V.filter (fun y ↦ j ≤ signedHeight p (sourceDepth A p) y)).card := by
      intro j hj hdepth
      have ha : A.filter (fun x ↦ j ≤ x.factorization p) =
          A.filter (fun x ↦ p^j ∣ x) := by
        ext x
        simp only [mem_filter]
        exact and_congr_right fun hx ↦ (hpr.pow_dvd_iff_le_factorization (hA x hx).1.ne').symm
      rw [ha]
      simp only [signedHeight_layer_iff p (sourceDepth A p) j _ hpr hdepth]
      exact h p hp j (mem_Icc.mpr ⟨hj,hdepth⟩)
    have hcap := cap_tail_of_layer_counts (signedHeight p (sourceDepth A p)) V
      (fun x ↦ x.factorization p) A (sourceDepth A p) hl 0 t (Nat.zero_le _) ht
    simpa [cap] using hcap
  obtain ⟨B,_,hb,hdiv⟩ := PendingProduct.exists_signed_product_of_pending
    A V z W W (fun _ ↦ 0) le_rfl hA hv hh
  have hb0 : B = ∅ := card_eq_zero.mp (by simpa using hb)
  simpa [hb0] using hdiv

/-- The same occupied sites may be credited at several bases. Taking
the union of independently optimal repairs cannot cost more than their
sum and preserves every separate prime-power layer. -/
theorem joint (A : Finset ℕ) (V : Finset ℤ) (z : ℤ) (W : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) (hv : V ⊆ signedSites z W) :
    ∃ X ⊆ signedSites z W, V ⊆ X ∧ X.card ≤ cost A V ∧
      (∀ p ∈ primes A, Paid A X p) ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  have ex : ∀ p, ∃ T, p ∈ primes A →
      T ⊆ signedSites z W \ V ∧ T.card ≤ loss A V p ∧ Paid A (V ∪ T) p := by
    intro p
    by_cases hp : p ∈ primes A
    · obtain ⟨T,hT⟩ := (exact_loss A V z W p _ (Nat.prime_of_mem_primeFactors hp) hA).mpr
        (le_rfl : loss A V p ≤ loss A V p)
      exact ⟨T,fun _ ↦ hT⟩
    · exact ⟨∅,fun h ↦ False.elim (hp h)⟩
  choose T hT using ex
  let X := V ∪ (primes A).biUnion T
  have hx : X ⊆ signedSites z W :=
    union_subset hv (biUnion_subset.mpr (fun p hp ↦ (hT p hp).1.trans sdiff_subset))
  have hpay : ∀ p ∈ primes A, Paid A X p := by
    intro p hp j hj
    have hsub : V ∪ T p ⊆ X := union_subset_union Subset.rfl (subset_biUnion_of_mem T hp)
    exact ((hT p hp).2.2 j hj).trans (card_le_card (mono hsub _))
  refine ⟨X,hx,subset_union_left,?_,hpay,product A X z W hA hx hpay⟩
  exact (card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum (fun p hp ↦ (hT p hp).2.1))) _)

end Erdos708.Density
