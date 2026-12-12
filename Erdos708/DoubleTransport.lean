module
public import Erdos708.DoubleGroups

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner


variable {α β γ : Type*} [DecidableEq α]

/-- Integral transport of two colors to two owners per row. Each
owner type obtains exactly its prescribed number of assignments;
the ticket of a row can visit either owner of that row. -/
theorem transport (R : Finset α) (ty : α × Bool → β)
    (slot : Bool → α × Bool → γ)
    (hi : ∀ c, Set.InjOn (slot c) (twin R))
    (ht : ∀ i ∈ twin R, ∀ j ∈ twin R, slot true i = slot false j → ty i = ty j) :
    ∃ f : α × Bool → α × Bool, ∃ b : α × Bool → Bool,
      Set.InjOn f (twin R) ∧ (twin R).image f = twin R ∧
      (∀ i ∈ twin R, ty (f i) = ty (i.1,b i)) ∧
      Set.InjOn (fun i ↦ slot i.2 (i.1,b i)) (twin R) := by
  classical
  obtain ⟨π,hπ,hm,hty,hslot⟩ := align _ ty _ _ (hi false) (hi true) ht
  let g := fun c : Bool ↦ if c then π else id
  have hm' : ∀ c, Set.MapsTo (g c) (twin R) (twin R) := by
    rintro (_|_)
    · exact fun _ h ↦ h
    exact hm
  have hi' : ∀ c, Set.InjOn (g c) (twin R) := by
    rintro (_|_)
    · exact fun _ _ _ _ h ↦ h
    exact hπ
  obtain ⟨f,hf,he,hopt⟩ := assign R g hm' hi'
  have hb : ∀ i : α × Bool, ∃ b : Bool, i ∈ twin R → f i = g i.2 (i.1,b) := by
    intro i
    by_cases h : i ∈ twin R
    · obtain ⟨b,hb⟩ := hopt _ h
      exact ⟨b,fun _ ↦ hb⟩
    exact ⟨false,fun hi ↦ False.elim (h hi)⟩
  choose b hb using hb
  have hh : ∀ i ∈ twin R, (i.1,b i) ∈ twin R :=
    fun i h ↦ mem_twin.mpr ((mem_twin (i := i)).mp h)
  have halign : ∀ c d, ∀ i ∈ twin R, ∀ j ∈ twin R,
      slot c i = slot d j → g c i = g d j := by
    rintro (_|_) (_|_) i hi' j hj he
    · exact congrArg _ (hi false hi' hj he)
    · exact (hslot j hj i hi' he.symm).symm
    · exact hslot i hi' j hj he
    · exact congrArg _ (hi true hi' hj he)
  refine ⟨f,b,hf,he,?_,?_⟩
  · intro i h
    rw [hb i h]
    unfold g
    split
    · exact hty _ (hh i h)
    rfl
  intro i hi j hj he
  exact hf hi hj ((hb i hi).trans ((halign _ _ _ (hh i hi) _ (hh j hj) he).trans (hb j hj).symm))

end Erdos708.Double
