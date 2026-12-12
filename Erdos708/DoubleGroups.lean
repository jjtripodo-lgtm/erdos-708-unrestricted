module
public import Erdos708.DoubleAlign

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner


variable {α : Type*}

def twin (R : Finset α) := R ×ˢ (univ : Finset Bool)

theorem mem_twin {R : Finset α} {i : α × Bool} : i ∈ twin R ↔ i.1 ∈ R := by
  simp [twin]

theorem twin_card (R : Finset α) : (twin R).card = R.card * 2 := by
  simp [twin]

/-- A pair of injective proposal maps suffices. On any ticket cut,
both owner alternatives of every red ticket fit into the union
injectively, and the same holds separately for the blue tickets. -/
theorem assign [DecidableEq α] (R : Finset α) (g : Bool → α × Bool → α × Bool)
    (hm : ∀ c, Set.MapsTo (g c) (twin R) (twin R))
    (hi : ∀ c, Set.InjOn (g c) (twin R)) :
    ∃ f : α × Bool → α × Bool, Set.InjOn f (twin R) ∧
      (twin R).image f = twin R ∧
      ∀ i ∈ twin R, ∃ b : Bool, f i = g i.2 (i.1,b) := by
  classical
  let I := twin R
  let M := fun i : ↥I ↦ (univ : Finset Bool).image (fun b ↦ g i.val.2 (i.val.1,b))
  have hall : ∀ U : Finset ↥I, U.card ≤ (U.biUnion M).card := by
    intro U
    let D := fun c ↦ U.filter (fun i ↦ i.val.2 = c)
    have hd : ∀ c, (D c).card * 2 ≤ (U.biUnion M).card := by
      intro c
      rw [← twin_card]
      let f := fun j : ↥I × Bool ↦ g c (j.1.val.1,j.2)
      have ht : ∀ i ∈ twin (D c), (i.1.val.1,i.2) ∈ twin R :=
        fun i _ ↦ mem_twin.mpr ((mem_twin (i := i.1.val)).mp i.1.property)
      apply card_le_card_of_injOn f
      · intro i h
        obtain ⟨hu,he⟩ := mem_filter.mp (mem_twin.mp (mem_coe.mp h))
        exact mem_biUnion.mpr ⟨i.1,hu,mem_image.mpr ⟨i.2,mem_univ _,by simp [f,he]⟩⟩
      · intro i h j h' he
        obtain ⟨h1,h2⟩ := Prod.mk.inj (hi c (ht _ h) (ht _ h') he)
        have h3 := (mem_filter.mp (mem_twin.mp (mem_coe.mp h))).2
        have h4 := (mem_filter.mp (mem_twin.mp (mem_coe.mp h'))).2
        exact Prod.ext (Subtype.ext (Prod.ext h1 (h3.trans h4.symm))) h2
    have hh : (D true).card + (D false).card = U.card := by
      simpa [D] using card_filter_add_card_filter_not (s := U) (fun i ↦ i.val.2 = true)
    have := hd true
    have := hd false
    omega
  obtain ⟨a,ha,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  let f := fun i ↦ if h : i ∈ I then a ⟨i,h⟩ else i
  have hf : Set.InjOn f I := by
    intro i h j h' he
    simp only [f,dite_eq_left (mem_coe.mp h),dite_eq_left (mem_coe.mp h')] at he
    exact congrArg Subtype.val (ha he)
  have hopt : ∀ i ∈ I, ∃ b : Bool, f i = g i.2 (i.1,b) := by
    intro i h
    obtain ⟨b,_,he⟩ := mem_image.mp (hmem ⟨i,h⟩)
    exact ⟨b,by simp only [f,dite_eq_left h]; exact he.symm⟩
  refine ⟨f,hf,?_,hopt⟩
  apply eq_of_subset_of_card_le _ (card_image_of_injOn hf).ge
  intro j hj
  obtain ⟨i,h,rfl⟩ := mem_image.mp hj
  obtain ⟨b,he⟩ := hopt i h
  rw [he]
  exact hm _ (mem_twin.mpr ((mem_twin (i := i)).mp h))

end Erdos708.Double
