module
public import Erdos708.OwnerAugment

@[expose] public section

set_option warningAsError true
namespace Erdos708.Owner
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock


/-- Every ticket carries one owner block and a monochromatic
prefix of smaller blocks. The original row identities need not
be coupled between those two ledgers. -/
structure Layout (ι : Type*) where
  I : Finset ι
  color : ι → Bool
  baseColor : ℕ → Bool
  owner : ι → ℕ
  height : ι → ℕ
  layer : ι → ℕ → ℕ
  site : ι → ℤ
  backup : ι → ℤ

namespace Layout
variable {ι : Type*} (L : Layout ι)

def cross (i : ι) := L.color i ≠ L.baseColor (L.owner i)
def safe (i : ι) := ∀ j ∈ L.I, L.site j = L.site i → L.layer i (L.owner j) = 0
def risk (i : ι) := ∃ j ∈ L.I, L.backup j = L.site i ∧ 0 < L.layer j (L.owner i)
def guarded := (∀ i ∈ L.I, ∃ j ∈ L.I, L.site j = L.site i ∧ L.safe j) ∧
  (∀ i ∈ L.I, L.risk i → ∃ j ∈ L.I, L.site j = L.site i ∧ L.safe j ∧
    L.color j ≠ L.baseColor (L.owner i)) ∧
  (∀ i ∈ L.I, ∀ j ∈ L.I, L.site i = L.site j → L.risk i → L.risk j → i = j)

/-- The same-color owners must miss their backup blockers. But a
cross-color owner can hit a blocker, and many same-color owners may
share its site. -/
def SingleCross :=
  (∀ i ∈ L.I, L.risk i → L.cross i) ∧
  (∀ i ∈ L.I, ∀ j ∈ L.I, L.site i = L.site j → L.cross i → L.cross j → i = j)

def powHit (x : ℤ) (p j : ℕ) := (↑(p^j : ℕ) : ℤ) ∣ x

structure Ready (U : Finset ℤ) : Prop where
  site_in : ∀ i ∈ L.I, L.site i ∈ U
  backup_in : ∀ i ∈ L.I, L.backup i ∈ U
  owner_inj : Set.InjOn (fun i ↦ (L.site i,L.owner i)) L.I
  backup_inj : Set.InjOn (fun i ↦ (L.backup i,L.color i)) L.I
  owner_paid : ∀ i ∈ L.I, powHit (L.site i) (L.owner i) (L.height i)
  charge : ∀ i ∈ L.I, ∀ p, 0 < L.layer i p →
    L.baseColor p = L.color i ∧ p < L.owner i ∧
    powHit (L.site i) p (L.layer i p) ∧ powHit (L.backup i) p (L.layer i p)

variable {L} {U : Finset ℤ}

theorem SingleCross.guards (h : L.SingleCross) (v : L.Ready U) : L.guarded := by
  classical
  refine ⟨?_,?_,fun i hi j hj he hri hrj ↦ h.2 i hi j hj he (h.1 i hi hri) (h.1 j hj hrj)⟩
  · intro i hi
    let S := L.I.filter (fun j ↦ L.site j = L.site i)
    obtain ⟨j,hj,hmin⟩ := exists_min_image S L.owner ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    obtain ⟨hj',he⟩ := mem_filter.mp hj
    refine ⟨j,hj',he,?_⟩
    intro k hk hx
    by_contra hn
    have hl := (v.charge j hj' _ (Nat.pos_of_ne_zero hn)).2.1
    exact not_lt.mpr (hmin k (mem_filter.mpr ⟨hk,hx.trans he⟩)) hl
  intro i hi hr
  let S := L.I.filter (fun j ↦ L.site j = L.site i ∧ L.color j = L.color i)
  obtain ⟨j,hj,hmin⟩ := exists_min_image S L.owner ⟨i,mem_filter.mpr ⟨hi,rfl,rfl⟩⟩
  obtain ⟨hj',he,hc⟩ := mem_filter.mp hj
  have hcross := h.1 i hi hr
  refine ⟨j,hj',he,?_,by rw [hc]; exact hcross⟩
  intro k hk hx
  by_contra hn
  obtain ⟨hcol,hlt,_⟩ := v.charge j hj' _ (Nat.pos_of_ne_zero hn)
  have hki := hx.trans he
  have hkc : L.color k = L.color i := by
    by_contra hne
    have hc' : L.cross k := fun h' ↦ hne (h'.trans (hcol.trans hc))
    exact hne (congrArg L.color (h.2 k hk i hi hki hc' hcross))
  exact not_lt.mpr (hmin k (mem_filter.mpr ⟨hk,hki,hkc⟩)) hlt

end Layout
end Erdos708.Owner
