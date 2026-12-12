module
public import Erdos708.PhysicalRowPlan

@[expose] public section


set_option warningAsError true

namespace Erdos708.ClassifiedRows
open Finset Erdos708.RowPlan Erdos708.TwoReservedRows Erdos708.OccupiedSeedCapRepair

/-- Index a literal menu list by the rows that requested it, preserving
multiplicity even when two rows have the same modulus. -/
private theorem listify (S : Finset ℕ) (m : ℕ → Finset ℤ) :
    ∃ l : List (Finset ℤ), ∃ e : ↥S ≃ Fin l.length,
      l.length = S.card ∧ ∀ i : ↥S, l.get (e i) = m i := by
  let u := Fintype.equivFin ↥S
  let f := fun j ↦ m (u.symm j)
  let l := List.ofFn f
  have he : Fintype.card ↥S = l.length := (List.length_ofFn).symm
  refine ⟨l, u.trans (finCongr he), he.symm.trans (Fintype.card_coe _), ?_⟩
  intro i
  change (List.ofFn f).get _ = _
  rw [List.get_ofFn]
  change m (u.symm (u i)) = m i
  rw [Equiv.symm_apply_apply]

/-- Static arithmetic data. Each paid first leg is either hard or easy;
each paid second leg comes from an easy row with no residual. -/
structure Split (rows H : Finset ℕ) (K W : ℕ) where
  d : ℕ → ℕ
  e : ℕ → ℕ
  r : ℕ → ℕ
  product : ∀ x ∈ rows, d x * e x * r x = x
  hard : ∀ x ∈ H, x ∈ rows ∧ d x ≠ 1
  easy : ∀ x ∈ rows, d x ≠ 1 → x ∉ H → d x * K ≤ W
  dual : ∀ x ∈ rows, e x ≠ 1 → d x ≠ 1 ∧ x ∉ H ∧ r x = 1 ∧ e x * (2*K-2) ≤ W
  low : ∀ x ∈ rows, d x = 1 → (r x).primeFactors.card ≤ 2
  single : ∀ x ∈ rows, d x ≠ 1 → (r x).primeFactors.card ≤ 1

namespace Split
variable {rows H : Finset ℕ} {K W : ℕ} (s : Split rows H K W)

def paid := rows.filter (fun x ↦ s.d x ≠ 1)
def first := s.paid \ H
def second := rows.filter (fun x ↦ s.e x ≠ 1)
def factors (u : ℕ × Bool) := if u.2 then s.e u.1 else s.d u.1

theorem cost (x : ℕ) (hx : x ∈ rows) :
    ((univ : Finset Bool).filter (fun i ↦ s.factors (x,i) ≠ 1)).card +
      (s.r x).primeFactors.card ≤ 2 := by
  have hu : (univ : Finset Bool) = {false,true} := by decide
  rw [hu]
  by_cases he : s.e x = 1
  · by_cases hd : s.d x = 1
    · simpa [factors, hd, he] using s.low x hx hd
    · have hl := s.single x hx hd
      simp [Finset.filter_insert, Finset.filter_singleton, factors, hd, he]
      omega
  · obtain ⟨hd,_,hr,_⟩ := s.dual x hx he
    simp [Finset.filter_insert, Finset.filter_singleton, factors, hd, he, hr]

theorem second_first : s.second ⊆ s.first := by
  intro x hx
  obtain ⟨hrow,he⟩ := mem_filter.mp hx
  obtain ⟨hd,hn,_,_⟩ := s.dual x hrow he
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hrow,hd⟩,hn⟩

theorem paid_card : H.card + s.first.card = s.paid.card := by
  have hsub : H ⊆ s.paid := fun x hx ↦ mem_filter.mpr (s.hard x hx)
  rw [first, card_sdiff_of_subset hsub]
  have := card_le_card hsub
  omega

/-- A position names a unique source leg. -/
def addr : ↥H ⊕ (↥s.first ⊕ ↥s.second) → ℕ × Bool :=
  Sum.elim (fun i ↦ (i.val,false))
    (Sum.elim (fun i ↦ (i.val,false)) (fun i ↦ (i.val,true)))

theorem addr_injective : Function.Injective s.addr := by
  rintro (i|i|i) (j|j|j) he
  all_goals simp only [addr, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at he
  · exact congrArg Sum.inl (Subtype.ext he.1)
  · exact False.elim ((mem_sdiff.mp j.property).2 (he.1 ▸ i.property))
  · cases he.2
  · exact False.elim ((mem_sdiff.mp i.property).2 (he.1.symm ▸ j.property))
  · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext he.1))
  · cases he.2
  · cases he.2
  · cases he.2
  · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext he.1))

theorem addr_mem (i : ↥H ⊕ (↥s.first ⊕ ↥s.second)) :
    s.addr i ∈ active rows s.factors := by
  rw [mem_active]
  rcases i with i|i|i
  · exact s.hard _ i.property
  · exact mem_filter.mp (mem_sdiff.mp i.property).1
  · exact mem_filter.mp i.property

/-- All active legs are booked automatically, with no extraneous slots. -/
noncomputable def booking : (↥H ⊕ (↥s.first ⊕ ↥s.second)) ≃ ↥(active rows s.factors) :=
  Equiv.ofBijective (fun i ↦ ⟨s.addr i,s.addr_mem i⟩) (by
    constructor
    · intro i j he
      exact s.addr_injective (congrArg Subtype.val he)
    · rintro ⟨⟨x,j⟩,hx⟩
      obtain ⟨hrow,hne⟩ := mem_active.mp hx
      cases j
      · by_cases h : x ∈ H
        · exact ⟨Sum.inl ⟨x,h⟩,rfl⟩
        · exact ⟨Sum.inr (Sum.inl ⟨x,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hrow,hne⟩,h⟩⟩),rfl⟩
      · exact ⟨Sum.inr (Sum.inr ⟨x,mem_filter.mpr ⟨hrow,hne⟩⟩),rfl⟩)

end Split

private theorem list_bounds {S : Finset ℕ} {L : ℤ} {W n : ℕ} {d : ℕ → ℕ}
    {l : List (Finset ℤ)} (e : ↥S ≃ Fin l.length)
    (he : ∀ i : ↥S, l.get (e i) = menu L W (d i))
    (hb : ∀ x ∈ S, 0 < d x ∧ d x * n ≤ W) :
    ∀ B ∈ l, B ⊆ signedSites L W ∧ n ≤ B.card := by
  intro B hB
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hB
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [he]
  obtain ⟨hd,hw⟩ := hb _ i.property
  exact ⟨filter_subset _ _, menu_card_ge_of_mul_le L W _ n hd hw⟩

/-- Finite-screen route, with the physical layer fully discharged.
Arithmetic still supplies the row classifier and the compressed Hall screen.
The interval may be negative or contain zero. -/
theorem cover {D : Type} [DecidableEq D] (A H : Finset ℕ) (L : ℤ) (W K a b : ℕ)
    (hK : 2 ≤ K) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ W)
    (s : Split (A \ {a,b}) H K W) (hcount : s.paid.card ≤ K-2)
    (typeOf : ↥H → D) (modulus mult : D → ℕ)
    (hmod : ∀ i, modulus (typeOf i) = s.d i)
    (hcnt : ∀ d, ((univ : Finset ↥H).filter (fun i ↦ typeOf i = d)).card ≤ mult d)
    (hHall : ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ d ∈ S, mult d) ≤
        (S.biUnion (fun d ↦ menu L W (modulus d))).card) :
    ∃ X ⊆ signedSites L W, X.card ≤ 2*A.card-2 ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨l,u,hlen,hu⟩ := listify s.first (fun x ↦ menu L W (s.d x))
  obtain ⟨m,v,hmn,hv⟩ := listify s.second (fun x ↦ menu L W (s.e x))
  let bank := fun d ↦ menu L W (modulus d)
  have hn : ∀ x ∈ A \ ({a,b} : Finset ℕ), 0 < s.d x ∧ 0 < s.e x := by
    intro x hx
    have hp := (hA x (mem_sdiff.mp hx).1).1
    rw [← s.product x hx] at hp
    constructor
    · by_contra! h; rw [Nat.eq_zero_of_le_zero h,zero_mul,zero_mul] at hp; omega
    · by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero,zero_mul] at hp; omega
  have hF : ∀ B ∈ l, B ⊆ signedSites L W ∧ K ≤ B.card := by
    apply list_bounds (d := s.d) u hu
    intro x hx
    obtain ⟨hd,hnot⟩ := mem_sdiff.mp hx
    obtain ⟨hr,hd⟩ := mem_filter.mp hd
    exact ⟨(hn x hr).1, s.easy x hr hd hnot⟩
  have hS : ∀ B ∈ m, B ⊆ signedSites L W ∧ 2*K-2 ≤ B.card := by
    apply list_bounds (d := s.e) v hv
    intro x hx
    obtain ⟨hr,he⟩ := mem_filter.mp hx
    exact ⟨(hn x hr).2, (s.dual x hr he).2.2.2⟩
  let slots := (Equiv.refl ↥H).sumCongr (u.sumCongr v)
  let order := s.booking.symm.trans slots
  have pays : ∀ f : ↥(active (A \ {a,b}) s.factors), ∀ y ∈ menus typeOf bank l m (order f),
      (s.factors f : ℤ) ∣ y := by
    intro f y hy
    obtain ⟨i,rfl⟩ := s.booking.surjective f
    change y ∈ menus typeOf bank l m (slots (s.booking.symm (s.booking i))) at hy
    rw [Equiv.symm_apply_apply] at hy
    rcases i with i|i|i
    · change y ∈ menu L W (modulus (typeOf i)) at hy
      rw [hmod] at hy
      exact (mem_filter.mp hy).2
    · change y ∈ l.get (u i) at hy
      rw [hu] at hy
      exact (mem_filter.mp hy).2
    · change y ∈ m.get (v i) at hy
      rw [hv] at hy
      exact (mem_filter.mp hy).2
  have hcap : Fintype.card ↥H + l.length ≤ K-2 := by
    rwa [Fintype.card_coe, hlen, s.paid_card]
  have hparts : m.length ≤ l.length := by
    rw [hmn, hlen]
    exact card_le_card s.second_first
  exact RowPlan.cover A L W W K a b typeOf bank mult l m hK ha hb hab le_rfl hA hcap
    hparts (fun _ ↦ filter_subset _ _) hcnt hHall hF hS
    ⟨s.factors,s.r,s.product,order,pays,s.cost⟩

end Erdos708.ClassifiedRows
