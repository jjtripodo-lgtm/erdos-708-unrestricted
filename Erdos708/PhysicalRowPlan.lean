module
public import Mathlib.Data.Finset.Sum
public import Erdos708.FiniteRowCharge

@[expose] public section


set_option warningAsError true
namespace Erdos708.PhysicalSlots
open Finset Erdos708.FiniteHallGreedy Erdos708.FiniteRowCharge
open Erdos708.OccupiedSeedCapRepair

/-- Every position in a menu list has its own fresh site. Menus may repeat. -/
theorem indexed {S T : Finset ℤ} {menus : List (Finset ℤ)} (h : Allocation S menus T) :
    S ⊆ T ∧ ∃ f : Fin menus.length → ℤ, Function.Injective f ∧
      ∀ i, f i ∈ menus.get i ∧ f i ∈ T ∧ f i ∉ S := by
  induction h with
  | nil S => exact ⟨Subset.rfl, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | @cons S B bs T x hx hf tail ih =>
    obtain ⟨ht, g, hg, hmem⟩ := ih
    refine ⟨(Finset.subset_insert x S).trans ht, Fin.cases x g, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun k ↦ ?_) i <;> refine Fin.cases ?_ (fun l ↦ ?_) j
      · exact fun _ ↦ rfl
      · intro he
        change x = g l at he
        exact False.elim ((hmem l).2.2 (by simp [he]))
      · intro he
        change g k = x at he
        exact False.elim ((hmem k).2.2 (by simp [he]))
      · exact fun he ↦ congrArg Fin.succ (hg (show g k = g l from he))
    · intro i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · exact ⟨hx, ht (by simp), hf⟩
      · exact ⟨(hmem k).1, (hmem k).2.1, fun h ↦ (hmem k).2.2 (mem_insert_of_mem h)⟩

/-- Combine two families without relying on distinct menu *values*. -/
theorem append {X Y : Type} {S T V : Finset ℤ} {f : X → ℤ} {g : Y → ℤ}
    {m : X → Finset ℤ} {n : Y → Finset ℤ}
    (hst : S ⊆ T) (htv : T ⊆ V)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hm : ∀ i, f i ∈ m i ∧ f i ∈ T ∧ f i ∉ S)
    (hn : ∀ j, g j ∈ n j ∧ g j ∈ V ∧ g j ∉ T) :
    Function.Injective (Sum.elim f g) ∧
    ∀ i, Sum.elim f g i ∈ Sum.elim m n i ∧ Sum.elim f g i ∈ V ∧ Sum.elim f g i ∉ S := by
  constructor
  · rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hf he)
    · exact False.elim ((hn j).2.2 ((show f i = g j from he) ▸ (hm i).2.1))
    · exact False.elim ((hn i).2.2 ((show g i = f j from he).symm ▸ (hm j).2.1))
    · exact congrArg Sum.inr (hg he)
  · rintro (i|j)
    · exact ⟨(hm i).1, htv (hm i).2.1, (hm i).2.2⟩
    · exact ⟨(hn j).1, (hn j).2.1, fun h ↦ (hn j).2.2 (hst h)⟩

end Erdos708.PhysicalSlots

set_option warningAsError true
namespace Erdos708.RowPlan
open Finset Erdos708.FiniteHallGreedy Erdos708.FiniteRowCharge
open Erdos708.OccupiedSeedCapRepair

/-- An active address is a nonunit, indexed by its original row and leg. -/
def active (rows : Finset ℕ) (factor : ℕ × Bool → ℕ) : Finset (ℕ × Bool) :=
  (rows ×ˢ (univ : Finset Bool)).filter (fun f ↦ factor f ≠ 1)

theorem mem_active {rows : Finset ℕ} {factor : ℕ × Bool → ℕ} {f : ℕ × Bool} :
    f ∈ active rows factor ↔ f.1 ∈ rows ∧ factor f ≠ 1 := by simp [active]

/-- A plan has no sites, assignments, or valuation assumptions. Each
nonunit column is booked into a specific menu position, once and only
once. The deferred column is charged per distinct prime, not exponent. -/
structure Plan (rows : Finset ℕ) {X : Type} (menu : X → Finset ℤ) where
  factor : ℕ × Bool → ℕ
  rest : ℕ → ℕ
  product : ∀ a ∈ rows, factor (a,false) * factor (a,true) * rest a = a
  order : ↥(active rows factor) ≃ X
  pays : ∀ f : ↥(active rows factor), ∀ y ∈ menu (order f), (factor f : ℤ) ∣ y
  cost : ∀ a ∈ rows, ((univ : Finset Bool).filter (fun i ↦ factor (a,i) ≠ 1)).card +
    (rest a).primeFactors.card ≤ 2

def tickets {rows : Finset ℕ} {X : Type} {menu : X → Finset ℤ}
    (plan : Plan rows menu) (p : ℕ) : ℕ := (rows.filter (fun a ↦ p ∣ plan.rest a)).card

/-- All site costs are derived from individual rows. Counting a second
leg after deferring a nonunit factor cannot pass the row cost test. -/
theorem budget {rows : Finset ℕ} {X : Type} [Fintype X] {menu : X → Finset ℤ}
    (plan : Plan rows menu) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ a ∈ rows, plan.rest a ≠ 0) :
    Fintype.card X + ∑ p ∈ P, tickets plan p ≤ 2 * rows.card := by
  have horder : Fintype.card X = ∑ a ∈ rows,
      ((univ : Finset Bool).filter (fun i ↦ plan.factor (a,i) ≠ 1)).card := by
    rw [← Fintype.card_congr plan.order, Fintype.card_coe]
    simp only [active, card_eq_sum_ones, sum_filter, sum_product]
  have hsum : (∑ p ∈ P, tickets plan p) =
      ∑ a ∈ rows, (P.filter (fun p ↦ p ∣ plan.rest a)).card := by
    simp_rw [tickets, card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [horder, hsum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _a ∈ rows, 2 := by
      apply sum_le_sum
      intro a ha
      have hsub : P.filter (fun p ↦ p ∣ plan.rest a) ⊆ (plan.rest a).primeFactors := by
        intro p hp
        obtain ⟨hpP,hd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hP p hpP,hd,hr a ha⟩
      exact (Nat.add_le_add_left (card_le_card hsub) _).trans (plan.cost a ha)
    _ = _ := by simp [Nat.mul_comm]

/-- Decode a successful matching, without needing to guess a destination
for inactive legs. Dummy zeros below are unreachable for paid legs. -/
def realize {A C : Finset ℕ} {R V : Finset ℤ} {X : Type} {menu : X → Finset ℤ}
    (plan : Plan (A \ C) menu) (hA : ∀ a ∈ A, 0 < a)
    (f : X → ℤ) (hf : Function.Injective f)
    (hm : ∀ i, f i ∈ menu i ∧ f i ∈ V ∧ f i ∉ R) : FactorPlacement A C R V where
  factor := plan.factor
  rest := plan.rest
  site u := if h : u ∈ active (A \ C) plan.factor then f (plan.order ⟨u,h⟩) else 0
  factor_nonzero := by
    rintro ⟨a,i⟩ ha hz
    have he := plan.product a ha
    have hn := hA a (mem_sdiff.mp ha).1
    cases i <;> simp only [hz, zero_mul, mul_zero] at he <;> omega
  rest_nonzero a ha hz := by
    have he := plan.product a ha
    have hn := hA a (mem_sdiff.mp ha).1
    rw [hz, mul_zero] at he
    omega
  product := plan.product
  selected u hu hn := by
    have ha := mem_active.mpr ⟨hu,hn⟩
    rw [dite_eq_left ha]
    exact mem_sdiff.mpr (hm _).2
  divisible u hu hn := by
    have ha := mem_active.mpr ⟨hu,hn⟩
    rw [dite_eq_left ha]
    exact plan.pays ⟨u,ha⟩ _ (hm _).1
  distinct u v hu hv hnu hnv he := by
    have hau := mem_active.mpr ⟨hu,hnu⟩
    have hav := mem_active.mpr ⟨hv,hnv⟩
    rw [dite_eq_left hau, dite_eq_left hav] at he
    exact congrArg Subtype.val (plan.order.injective (hf he))

end Erdos708.RowPlan

set_option warningAsError true
namespace Erdos708.RowPlan
open Finset Erdos708.FiniteHallGreedy Erdos708.FiniteRowCharge
open Erdos708.OccupiedSeedCapRepair

private abbrev sumFintype (X Y : Type) [Fintype X] [Fintype Y] : Fintype (X ⊕ Y) where
  elems := univ.disjSum univ
  complete := by rintro (_ | _) <;> simp

attribute [local instance] sumFintype

private theorem card_sum (X Y : Type) [Fintype X] [Fintype Y] :
    Fintype.card (X ⊕ Y) = Fintype.card X + Fintype.card Y :=
  Finset.card_disjSum _ _

/-- The literal positions, not a union of menus. A duplicated menu
therefore still requires a fresh representative in each occurrence. -/
def menus {Q D : Type} (typeOf : Q → D) (bank : D → Finset ℤ)
    (first second : List (Finset ℤ)) :
    Q ⊕ (Fin first.length ⊕ Fin second.length) → Finset ℤ :=
  Sum.elim (fun q ↦ bank (typeOf q)) (Sum.elim first.get second.get)

/-- Strict finite endpoint from static row arithmetic and menu counts.
No site assignment, global budget, layer inequality, or residual-prime
ticket bound is assumed. -/
theorem cover {Q D : Type} [Fintype Q] [DecidableEq D]
    (A : Finset ℕ) (L : ℤ) (M W K a b : ℕ)
    (typeOf : Q → D) (bank : D → Finset ℤ) (mult : D → ℕ)
    (first second : List (Finset ℤ))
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
    (plan : Plan (A \ {a,b}) (menus typeOf bank first second)) :
    ∃ X ⊆ signedSites L W, X.card ≤ 2*A.card-2 ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  apply cover_of_factor_placements A L M W K a b typeOf bank mult first second
    (tickets plan) hK ha hb hab hW hA hcount hparts hbank hcnt hHall hF hS
  · have hr : ∀ x ∈ A \ ({a,b} : Finset ℕ), plan.rest x ≠ 0 := by
      intro x hx hz
      have hp := (hA x (mem_sdiff.mp hx).1).1
      have he := plan.product x hx
      rw [hz, mul_zero] at he
      omega
    have hbudget := budget plan (∏ x ∈ A, x).primeFactors
      (fun _ h ↦ Nat.prime_of_mem_primeFactors h) hr
    have hsub : ({a,b} : Finset ℕ) ⊆ A := by exact insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩
    rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simpa using hab),
      card_singleton] at hbudget
    simp only [card_sum, Fintype.card_fin] at hbudget
    have hsize := card_le_card hsub
    rw [card_insert_of_notMem (by simpa using hab), card_singleton] at hsize
    omega
  · intro R f T V _ _ _ hf hfe ht hv
    obtain ⟨hst,g,hg,hgm⟩ := PhysicalSlots.indexed ht
    obtain ⟨htv,k,hk,hkm⟩ := PhysicalSlots.indexed hv
    obtain ⟨hjoin,hmem⟩ := PhysicalSlots.append hst htv hg hk hgm hkm
    have hhard : ∀ i, f i ∈ bank (typeOf i) ∧
        f i ∈ R ∪ Finset.univ.image f ∧ f i ∉ R := by
      intro i
      exact ⟨(mem_sdiff.mp (hfe i)).1, mem_union_right _ (mem_image_of_mem f (mem_univ i)),
        (mem_sdiff.mp (hfe i)).2⟩
    obtain ⟨hj,hm⟩ := PhysicalSlots.append Finset.subset_union_left (hst.trans htv)
      hf hjoin hhard hmem
    exact ⟨realize plan (fun x hx ↦ (hA x hx).1) _ hj hm, fun _ _ ↦ le_rfl⟩

end Erdos708.RowPlan
