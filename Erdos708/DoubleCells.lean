module
public import Erdos708.DoubleTransport

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner


open scoped Classical

/-- Nested observations, possibly infinitely many tests, but only
finitely many requested profiles. Two overlapping eligible lists
force the larger profile row into the smaller one's source quota. -/
theorem cells {ι κ σ : Type*} (I : Finset ι) (obs : ι → Set κ)
    (M : ι → Finset σ) (D : ι → ι → Prop)
    (chain : ∀ i ∈ I, ∀ j ∈ I, obs i ⊆ obs j ∨ obs j ⊆ obs i)
    (touch : ∀ i ∈ I, ∀ j ∈ I, obs i ⊆ obs j → ∀ x ∈ M i, x ∈ M j → D i j)
    (refl : ∀ i ∈ I, D i i)
    (cap : ∀ i ∈ I, (I.filter (D i)).card ≤ (M i).card)
    [Nonempty σ] :
    ∃ f : ι → σ, Set.InjOn f I ∧ ∀ i ∈ I, f i ∈ M i := by
  classical
  have hh : ∀ U ⊆ I, U.card ≤ (U.biUnion M).card := by
    intro U
    induction U using Finset.strongInductionOn
    rename_i U ih
    intro hu
    rcases U.eq_empty_or_nonempty with rfl|hn
    · simp
    let smaller := fun i ↦ U.filter (fun j ↦ obs j ⊆ obs i)
    obtain ⟨i,hi,hmin⟩ := exists_min_image U (fun i ↦ (smaller i).card) hn
    have hle : ∀ j ∈ U, obs i ⊆ obs j := by
      intro j hj
      rcases chain i (hu hi) j (hu hj) with h|h
      · exact h
      have hs : smaller j ⊆ smaller i := by
        intro k hk
        obtain ⟨hk,hkj⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hk,hkj.trans h⟩
      have he := eq_of_subset_of_card_le hs (hmin j hj)
      have him : i ∈ smaller j := he.symm ▸ (show i ∈ smaller i from mem_filter.mpr ⟨hi,Set.Subset.rfl⟩)
      exact (mem_filter.mp him).2
    let B := U.filter (fun j ↦ ¬ D i j)
    have hbi : i ∉ B := by
      exact fun h ↦ (mem_filter.mp h).2 (refl _ (hu hi))
    have hs : B ⊆ U := filter_subset _ _
    have hlt : B ⊂ U := (ssubset_iff_of_subset hs).mpr ⟨i,hi,hbi⟩
    have hb := ih B hlt (hs.trans hu)
    have hd : Disjoint (M i) (B.biUnion M) := by
      apply disjoint_left.mpr
      intro x hx hb
      obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp hj).2 (touch i (hu hi) j (hu (hs hj)) (hle j (hs hj)) x hx hy)
    have hcard := ((card_le_card (filter_subset_filter (D i) hu)).trans (cap i (hu hi)))
    have hh := Nat.add_le_add hcard hb
    rw [← card_union_of_disjoint hd] at hh
    have he : (U.filter (D i)).card + B.card = U.card := card_filter_add_card_filter_not _
    rw [he] at hh
    exact hh.trans (card_le_card (union_subset (subset_biUnion_of_mem M hi) (biUnion_subset.mpr (fun _ h ↦ subset_biUnion_of_mem M (hs h)))))
  let menu := fun i : ↥I ↦ M i.val
  have hHall : ∀ U : Finset ↥I, U.card ≤ (U.biUnion menu).card := by
    intro U
    have hs : U.image Subtype.val ⊆ I := by
      intro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact a.property
    have h := hh _ hs
    rw [card_image_of_injective _ Subtype.val_injective] at h
    apply h.trans
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨a,ha,hm⟩
  obtain ⟨g,hg,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' menu).mp hHall
  let f := fun i ↦ if h : i ∈ I then g ⟨i,h⟩ else Classical.ofNonempty
  refine ⟨f,?_,?_⟩
  · intro i hi j hj he
    simp only [f,dite_eq_left (mem_coe.mp hi),dite_eq_left (mem_coe.mp hj)] at he
    exact congrArg Subtype.val (hg he)
  · intro i hi
    rw [show f i = g ⟨i,hi⟩ by simp [f,hi]]
    exact hm _

end Erdos708.Double
