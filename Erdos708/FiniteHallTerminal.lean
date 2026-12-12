module
public import Erdos708.CappedHallSeed
public import Erdos708.FiniteHallGreedy
public import Erdos708.TwoReservedRows

@[expose] public section


set_option warningAsError true

namespace Erdos708.FiniteHallTerminal

open Finset Erdos708.OccupiedSeedCapRepair Erdos708.FiniteHallGreedy

/-- Sufficient literal interface for the K150 strict cover route. Arithmetic
supplies compressed Hall inequalities, greedy menu bounds, and per-prime
charges; Lean builds the two reserves, Hall seed, fresh placements, and
final product extension. K is arbitrary; no numerical checker is assumed
correct by this theorem. -/
theorem cover_of_capped_hall {Q D : Type} [Fintype Q] [DecidableEq D]
    (A : Finset ℕ) (L : ℤ) (M W K a b : ℕ)
    (typeOf : Q → D) (bank : D → Finset ℤ) (mult : D → ℕ)
    (first second : List (Finset ℤ)) (pending : ℕ → ℕ)
    (hK : 2 ≤ K) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hW : M ≤ W) (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hcount : Fintype.card Q + first.length ≤ K-2)
    (hparts : second.length ≤ first.length)
    (hbank : ∀ d, bank d ⊆ signedSites L W)
    (hcnt : ∀ d, ((Finset.univ : Finset Q).filter (fun q ↦ typeOf q = d)).card ≤ mult d)
    (hHall : ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ d ∈ S, mult d) ≤ (S.biUnion bank).card)
    (hF : ∀ B ∈ first, B ⊆ signedSites L W ∧ K ≤ B.card)
    (hS : ∀ B ∈ second, B ⊆ signedSites L W ∧ 2*K-2 ≤ B.card)
    (hbudget : 2 + Fintype.card Q + first.length + second.length +
      (∑ p ∈ (∏ x ∈ A, x).primeFactors, pending p) ≤ 2*A.card-2)
    (hcap : ∀ (R : Finset ℤ) (f : Q → ℤ) (T V : Finset ℤ),
      R ⊆ signedSites L W → R.card = 2 →
      (∀ d : ℕ, (({a,b} : Finset ℕ).filter (fun z ↦ d ∣ z)).card ≤
        (R.filter (fun y ↦ (d : ℤ) ∣ y)).card) →
      Function.Injective f → (∀ q, f q ∈ bank (typeOf q) \ R) →
      Allocation (R ∪ Finset.univ.image f) first T → Allocation T second V →
      ∀ p ∈ (∏ x ∈ A, x).primeFactors, ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) V t + pending p*t) :
    ∃ X ⊆ signedSites L W, X.card ≤ 2*A.card-2 ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨R, hRU, hRc, hRl⟩ := Erdos708.TwoReservedRows.reserve_layers L W a b
    (hA a ha).1 (hA b hb).1 ((hA a ha).2.trans hW) ((hA b hb).2.trans hW) hab
  obtain ⟨f, hf, hfe⟩ := Erdos708.CappedHallSeed.matching typeOf bank mult R (K-2)
    (by omega) hRc hcnt hHall
  let H := Finset.univ.image f
  have hHc : H.card = Fintype.card Q := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  have hRH : Disjoint R H := by
    refine Finset.disjoint_left.mpr ?_
    intro x hr hh
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hh
    exact (Finset.mem_sdiff.mp (hfe q)).2 hr
  have hHU : H ⊆ signedSites L W := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    exact hbank _ (Finset.mem_sdiff.mp (hfe q)).1
  exact Erdos708.FiniteHallGreedy.cover A L M W K R H first second hK hRc hRH
    (Finset.union_subset hRU hHU) (by simpa only [hHc] using hcount)
    hparts hF hS hW hA pending (by simpa only [hHc] using hbudget)
    (fun T V ht hv ↦ hcap R f T V hRU hRc hRl hf hfe ht hv)

end Erdos708.FiniteHallTerminal
