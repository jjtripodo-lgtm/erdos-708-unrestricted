module
public import Erdos708.DoubleQuota

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner

open scoped Classical
namespace Problem
variable (P : Problem)


noncomputable def free (U : Finset ℤ) (f : ℕ → ℤ) (c : Bool) (i : ℕ × Bool) :=
  P.raw U c i \ (P.R.filter (P.blocker c i)).image f

noncomputable def slots (U : Finset ℤ) (f : ℕ → ℤ) (c : Bool) (i : ℕ × Bool) :=
  (P.free U f c i).image (fun x ↦ (x,P.own i))

theorem mem_slots {U : Finset ℤ} {f : ℕ → ℤ} {c : Bool} {i : ℕ × Bool} {s : ℤ × ℕ} :
    s ∈ P.slots U f c i ↔ s.1 ∈ P.free U f c i ∧ P.own i = s.2 := by
  cases s
  simp [slots]

variable {P} {U : Finset ℤ} {f : ℕ → ℤ}

theorem OwnerQuota.card (h : P.OwnerQuota U) (f : ℕ → ℤ) (c : Bool) (i : ℕ × Bool)
    (hi : i ∈ twin P.R) :
    ((twin P.R).filter (P.genuine c i)).card ≤ (P.slots U f c i).card := by
  unfold slots
  rw [card_image_of_injective _ (show Function.Injective (fun x : ℤ ↦ (x,P.own i))
    from fun _ _ he ↦ congrArg Prod.fst he)]
  have hh := h c i hi
  have hc : ((P.R.filter (P.blocker c i)).image f).card ≤ (P.R.filter (P.blocker c i)).card :=
    card_image_le
  unfold free
  exact (Nat.le_sub_of_add_le ((Nat.add_le_add_left hc _).trans hh)).trans
    (le_card_sdiff _ _)

theorem type_eq {c d : Bool} {i j : ℕ × Bool} {s : ℤ × ℕ}
    (h : s ∈ P.slots U f c i) (h' : s ∈ P.slots U f d j) : P.ty i = P.ty j := by
  obtain ⟨hm,he⟩ := P.mem_slots.mp h
  obtain ⟨hm',he'⟩ := P.mem_slots.mp h'
  exact depth_eq (mem_filter.mp (mem_sdiff.mp hm).1).2.1
    (mem_filter.mp (mem_sdiff.mp hm').1).2.1 (he.trans he'.symm)

theorem OwnerQuota.matching (h : P.OwnerQuota U) (f : ℕ → ℤ) (c : Bool) :
    ∃ g, Set.InjOn g (twin P.R) ∧ ∀ i ∈ twin P.R, g i ∈ P.slots U f c i := by
  refine cells (twin P.R) (fun i ↦ P.mono c i.1) (P.slots U f c) (P.genuine c)
    (fun i _ j _ ↦ P.mono_chain c i.1 j.1) ?_
    (fun i _ ↦ ⟨rfl,Set.Subset.rfl,self_agrees _ i.1⟩) (h.card f c)
  intro i _ j _ he s hx hy
  exact ⟨type_eq hx hy,he,touch he
    (mem_filter.mp (mem_sdiff.mp (P.mem_slots.mp hx).1).1).2.2
    (mem_filter.mp (mem_sdiff.mp (P.mem_slots.mp hy).1).1).2.2⟩

theorem Reserved.protect (h : P.Reserved U f) {i : ℕ × Bool} (hi : i ∈ twin P.R)
    {a : ℕ} (ha : a ∈ P.R) {c : Bool} (hx : f a ∈ P.free U f c i) :
    P.own i ∉ P.left a := by
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
  exact fun hp ↦ hn (mem_image_of_mem _ (mem_filter.mpr ⟨ha,h.lift hi ha hp hr⟩))


end Problem
end Erdos708.Double

