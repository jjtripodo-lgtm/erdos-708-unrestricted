module
public import Erdos708.DensityJoint

@[expose] public section

set_option warningAsError true
namespace Erdos708.Owner
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock


/-- A backup injection plus arbitrary preferred edges. The result
covers every preferred target, preserving injectivity and using
no edges except the original alternatives. The preferred map need
not be injective: only its image needs preservation. -/
theorem augment {ι α : Type*} (I : Finset ι) (backup preferred : ι → α)
    (ok : ι → Prop) (h : Set.InjOn backup I) :
    ∃ g : ι → α, Set.InjOn g I ∧
      (∀ i ∈ I, g i = backup i ∨ ok i ∧ g i = preferred i) ∧
      ∀ i ∈ I, ok i → ∃ j ∈ I, g j = preferred i := by
  classical
  let f := fun (S : Finset ι) i ↦ if i ∈ S then preferred i else backup i
  let choices := I.powerset.filter (fun S ↦ (∀ i ∈ S, ok i) ∧ Set.InjOn (f S) I)
  have hn : choices.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp,?_⟩⟩
    simpa [f] using h
  obtain ⟨S,hs,hmax⟩ := exists_max_image choices Finset.card hn
  obtain ⟨hsub,ho,hi⟩ := mem_filter.mp hs
  refine ⟨f S,hi,?_,?_⟩
  · intro i _
    by_cases he : i ∈ S
    · exact Or.inr ⟨ho i he,by simp [f,he]⟩
    exact Or.inl (by simp [f,he])
  intro i hI hok
  by_contra hbad
  have hnot : i ∉ S := fun h ↦ hbad ⟨i,hI,by simp [f,h]⟩
  have he : ∀ j, j ≠ i → f (insert i S) j = f S j :=
    fun j hj ↦ by simp [f,hj]
  have hnew : insert i S ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hI (mem_powerset.mp hsub)),?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hok
      exact ho j hj
    · intro j hj k hk heq
      by_cases hj' : j = i
      · subst j
        by_cases hk' : k = i
        · exact hk'.symm
        rw [he k hk',show f (insert i S) i = preferred i by simp [f]] at heq
        exact False.elim (hbad ⟨k,hk,heq.symm⟩)
      by_cases hk' : k = i
      · subst k
        rw [he j hj',show f (insert i S) i = preferred i by simp [f]] at heq
        exact False.elim (hbad ⟨j,hj,heq⟩)
      rw [he j hj',he k hk'] at heq
      exact hi hj hk heq
  have := hmax _ hnew
  rw [card_insert_of_notMem hnot] at this
  omega

end Erdos708.Owner
