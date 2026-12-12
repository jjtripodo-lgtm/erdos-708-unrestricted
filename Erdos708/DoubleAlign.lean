module
public import Erdos708.OwnerAssembly

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner


/-- Pair the proposals on each exact owner type. Equal physical
slots are required to form a single pair. Unmatched proposals within
a type are paired arbitrarily. -/
theorem align {α β γ : Type*} (J : Finset α) (ty : α → β) (red blue : α → γ)
    (hr : Set.InjOn red J) (hb : Set.InjOn blue J)
    (ht : ∀ i ∈ J, ∀ j ∈ J, blue i = red j → ty i = ty j) :
    ∃ f : α → α, Set.InjOn f J ∧ Set.MapsTo f J J ∧
      (∀ i ∈ J, ty (f i) = ty i) ∧ ∀ i ∈ J, ∀ j ∈ J, blue i = red j → f i = j := by
  classical
  suffices aux : ∀ S ⊆ J,
      ∃ f : α → α, Set.InjOn f J ∧ Set.MapsTo f J J ∧
        (∀ i ∈ J, ty (f i) = ty i) ∧ ∀ i ∈ S, ∀ j ∈ J, blue i = red j → f i = j from
    aux J Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨id,fun _ _ _ _ h ↦ h,fun _ h ↦ h,fun _ _ ↦ rfl,by simp⟩
  | @insert i S hn ih =>
    intro hsub
    obtain ⟨hi,hs⟩ := insert_subset_iff.mp hsub
    obtain ⟨f,hf,hm,hft,he⟩ := ih hs
    by_cases ha : ∃ j ∈ J, blue i = red j
    swap
    · refine ⟨f,hf,hm,hft,?_⟩
      intro k hk j hj hx
      rcases mem_insert.mp hk with rfl|hk
      · exact False.elim (ha ⟨j,hj,hx⟩)
      exact he k hk j hj hx
    obtain ⟨j,hj,hij⟩ := ha
    let g := Equiv.swap (f i) j
    refine ⟨g ∘ f,fun _ ha _ hb h ↦ hf ha hb (g.injective h),?_,?_,?_⟩
    · intro k hk
      change g (f k) ∈ J
      by_cases h : f k = f i
      · simpa [g,h] using hj
      by_cases h' : f k = j
      · simpa [g,h'] using (mem_coe.mp (hm hi))
      rw [show g (f k) = f k from Equiv.swap_apply_of_ne_of_ne h h']
      exact hm hk
    · intro k hk
      have ht' : ty (f i) = ty j := (hft _ hi).trans (ht i hi j hj hij)
      change ty (g (f k)) = _
      rw [← hft k hk]
      by_cases h : f k = f i
      · simpa [g,h] using ht'.symm
      by_cases h' : f k = j
      · simpa [g,h'] using ht'
      rw [show g (f k) = f k from Equiv.swap_apply_of_ne_of_ne h h']
    intro k hk l hl hkl
    rcases mem_insert.mp hk with rfl|hk
    · have hjl := hr hj hl (hij.symm.trans hkl)
      simp [g,hjl]
    have hki : k ≠ i := fun h ↦ hn (h ▸ hk)
    have h1 : f k ≠ f i := fun h ↦ hki (hf (hs hk) hi h)
    have h2 : f k ≠ j := fun h ↦ hki (hb (hs hk) hi
      (hkl.trans ((congrArg red ((he k hk l hl hkl).symm.trans h)).trans hij.symm)))
    exact (Equiv.swap_apply_of_ne_of_ne h1 h2).trans (he k hk l hl hkl)

end Erdos708.Double
