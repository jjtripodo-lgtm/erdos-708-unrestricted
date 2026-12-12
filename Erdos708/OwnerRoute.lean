module
public import Erdos708.OwnerLayout

@[expose] public section

set_option warningAsError true
namespace Erdos708.Owner
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock

namespace Layout
variable {ι : Type*} {L : Layout ι} {U : Finset ℤ} {g : ι → ℤ}


structure Chosen (L : Layout ι) (g : ι → ℤ) : Prop where
  inj : Set.InjOn (fun i ↦ (g i,L.color i)) L.I
  route : ∀ i ∈ L.I, g i = L.backup i ∨ L.safe i ∧ g i = L.site i
  keep : ∀ i ∈ L.I, L.safe i → ∃ j ∈ L.I, g j = L.site i ∧ L.color j = L.color i

theorem Ready.choose (v : L.Ready U) : ∃ g, L.Chosen g := by
  obtain ⟨f,hf,hb,hk⟩ := augment L.I _ (fun i ↦ (L.site i,L.color i)) L.safe v.backup_inj
  have hc : ∀ i ∈ L.I, (f i).2 = L.color i := by
    intro i hi
    rcases hb _ hi with h|⟨_,h⟩ <;> rw [h]
  refine ⟨fun i ↦ (f i).1,⟨?_,?_,?_⟩⟩
  · intro i hi j hj he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    exact hf hi hj (Prod.ext h1 ((hc i hi).trans (h2.trans (hc j hj).symm)))
  · intro i hi
    rcases hb _ hi with h|⟨hs,h⟩
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr ⟨hs,congrArg Prod.fst h⟩
  · intro i hi hs
    obtain ⟨j,hj,he⟩ := hk i hi hs
    exact ⟨j,hj,congrArg Prod.fst he,(hc j hj).symm.trans (congrArg Prod.snd he)⟩

def clash (L : Layout ι) (g : ι → ℤ) :=
  L.I.filter (fun i ↦ ∃ j ∈ L.I, g j = L.site i ∧ 0 < L.layer j (L.owner i))

theorem Chosen.risk (c : L.Chosen g) {i : ι} (hi : i ∈ L.clash g) : L.risk i := by
  obtain ⟨hi',j,hj,he,hd⟩ := mem_filter.mp hi
  rcases c.route j hj with h|⟨hs,h⟩
  · exact ⟨j,hj,h.symm.trans he,hd⟩
  have := hs i hi' (he.symm.trans h)
  omega

theorem Chosen.locations (c : L.Chosen g) (h : L.guarded) (v : L.Ready U) :
    L.I.image L.site ⊆ L.I.image g ∧ L.I.image g ⊆ U := by
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,he,hs⟩ := h.1 _ hi
    obtain ⟨k,hk,hg,_⟩ := c.keep _ hj hs
    exact mem_image.mpr ⟨k,hk,hg.trans he⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rcases c.route i hi with h|⟨_,h⟩
  · rw [h]
    exact v.backup_in _ hi
  rw [h]
  exact v.site_in _ hi

/-- Every charged conflict lies on a site used by two differently
colored tickets. At most one conflict is charged to each such site. -/
theorem Chosen.refund (c : L.Chosen g) (h : L.guarded) (v : L.Ready U) :
    (L.I.image g).card + (L.clash g).card ≤ L.I.card := by
  classical
  let S := (L.I.image g).filter (fun x ↦ 2 ≤ (L.I.filter (fun i ↦ g i = x)).card)
  have hl : (L.clash g).card ≤ S.card := by
    apply card_le_card_of_injOn L.site
    · intro i hi
      obtain ⟨hi',j,hj,he,hd⟩ := mem_filter.mp (mem_coe.mp hi)
      obtain ⟨u,hu,hux,hs,hne⟩ := h.2.1 _ hi' (c.risk hi)
      obtain ⟨k,hk,hkx,hkc⟩ := c.keep _ hu hs
      refine mem_filter.mpr ⟨mem_image.mpr ⟨j,hj,he⟩,?_⟩
      have hne' : j ≠ k := by
        intro h
        subst k
        exact hne (hkc.symm.trans (v.charge j hj _ hd).1.symm)
      exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨hj,he⟩,k,
        mem_filter.mpr ⟨hk,hkx.trans hux⟩,hne'⟩
    · intro i hi j hj he
      exact h.2.2 _ (mem_filter.mp (mem_coe.mp hi)).1 _ (mem_filter.mp (mem_coe.mp hj)).1
        he (c.risk hi) (c.risk hj)
  suffices (L.I.image g).card + S.card ≤ L.I.card by omega
  conv_rhs => rw [card_eq_sum_card_image g L.I]
  unfold S
  rw [card_eq_sum_ones (L.I.image g),card_eq_sum_ones,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hpos : 0 < (L.I.filter (fun j ↦ g j = g i)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  split <;> omega

end Layout
end Erdos708.Owner
