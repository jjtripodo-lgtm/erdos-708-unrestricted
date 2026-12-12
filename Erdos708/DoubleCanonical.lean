module
public import Erdos708.DoubleProfiles
public import Mathlib.Data.Finset.Max

@[expose] public section


set_option warningAsError true

namespace Erdos708.Double
open Finset
open scoped Classical

/-- A total maximum; the default is used only off the high rows. -/
noncomputable def finTop (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h else 0

theorem finTop_mem {S : Finset ℕ} (h : S.Nonempty) : finTop S ∈ S := by
  rw [finTop, dite_eq_left h]
  exact max'_mem S h

theorem le_finTop {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x ≤ finTop S := by
  rw [finTop, dite_eq_left ⟨x,hx⟩]
  exact le_max' S x hx

def highRows (A : Finset ℕ) := A.filter (fun a ↦ 3 ≤ a.primeFactors.card)

noncomputable def topOwner (a : ℕ) := finTop a.primeFactors

noncomputable def nextOwner (a : ℕ) := finTop (a.primeFactors.erase (topOwner a))

theorem high_top_mem {a : ℕ} (ha : 3 ≤ a.primeFactors.card) :
    topOwner a ∈ a.primeFactors :=
  finTop_mem (card_pos.mp (by omega))

theorem high_next_mem_erase {a : ℕ} (ha : 3 ≤ a.primeFactors.card) :
    nextOwner a ∈ a.primeFactors.erase (topOwner a) := by
  apply finTop_mem
  apply card_pos.mp
  have h := card_erase_add_one (high_top_mem ha)
  omega

noncomputable def canonicalOwner (i : ℕ × Bool) :=
  if i.2 then topOwner i.1 else nextOwner i.1

theorem high_owner_mem {i : ℕ × Bool} (hi : 3 ≤ i.1.primeFactors.card) :
    canonicalOwner i ∈ i.1.primeFactors := by
  cases hb : i.2 with
  | false => simpa [canonicalOwner,hb] using (mem_erase.mp (high_next_mem_erase hi)).2
  | true => simpa [canonicalOwner,hb] using high_top_mem hi

theorem high_owner_diff {a : ℕ} (h : 3 ≤ a.primeFactors.card) :
    canonicalOwner (a,false) ≠ canonicalOwner (a,true) := by
  simpa [canonicalOwner] using (mem_erase.mp (high_next_mem_erase h)).1

theorem high_owner_small {i : ℕ × Bool} {p : ℕ}
    (hp : p ∈ i.1.primeFactors \ {canonicalOwner (i.1,false), canonicalOwner (i.1,true)}) :
    p < canonicalOwner i := by
  obtain ⟨hmem,hnot⟩ := mem_sdiff.mp hp
  have hn : p ≠ nextOwner i.1 ∧ p ≠ topOwner i.1 := by simpa [canonicalOwner] using hnot
  cases hb : i.2 with
  | false =>
    have h : p ≤ nextOwner i.1 := le_finTop (mem_erase.mpr ⟨hn.2,hmem⟩)
    simp only [canonicalOwner,hb, Bool.false_eq_true, ↓reduceIte]
    exact lt_of_le_of_ne h hn.1
  | true =>
    have h : p ≤ topOwner i.1 := le_finTop hmem
    simp only [canonicalOwner,hb, ↓reduceIte]
    exact lt_of_le_of_ne h hn.2

theorem highRows_subset (A : Finset ℕ) : highRows A ⊆ A :=
  filter_subset _ _

theorem not_high_rank {A : Finset ℕ} {a : ℕ} (ha : a ∈ A \ highRows A) :
    a.primeFactors.card ≤ 2 := by
  obtain ⟨hm, hn⟩ := mem_sdiff.mp ha
  have : ¬ 3 ≤ a.primeFactors.card := fun h ↦ hn (mem_filter.mpr ⟨hm,h⟩)
  omega

/-- Canonical high rows with precisely their two largest prime bases as owners.
The coloring is independent of this routing decision. -/
noncomputable def Problem.canonical (A : Finset ℕ) (clr : ℕ → Bool)
    (hA : ∀ a ∈ A, 0 < a) : Problem where
  R := highRows A
  own := canonicalOwner
  clr := clr
  pos a ha := hA a (mem_filter.mp ha).1
  member _ hi := high_owner_mem (mem_filter.mp (mem_twin.mp hi)).2
  diff _ ha := high_owner_diff (mem_filter.mp ha).2
  small _ _ _ hp := high_owner_small hp


end Erdos708.Double
