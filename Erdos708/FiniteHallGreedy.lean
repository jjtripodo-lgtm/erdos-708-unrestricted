module
public import Erdos708.PendingProduct

@[expose] public section

set_option warningAsError true

namespace Erdos708.FiniteHallGreedy
open Finset Erdos708.OccupiedSeedCapRepair

/-- A literal list of greedy menus, choosing one fresh site from each. -/
inductive Allocation {ι : Type} [DecidableEq ι] :
    Finset ι → List (Finset ι) → Finset ι → Prop
  | nil (S) : Allocation S [] S
  | cons {S menu menus T} (x : ι) (hx : x ∈ menu) (hf : x ∉ S)
      (tail : Allocation (insert x S) menus T) : Allocation S (menu :: menus) T

theorem allocation_facts {ι : Type} [DecidableEq ι]
    {S T U : Finset ι} {menus : List (Finset ι)}
    (h : Allocation S menus T) (hS : S ⊆ U)
    (hmenus : ∀ B ∈ menus, B ⊆ U) :
    S ⊆ T ∧ T ⊆ U ∧ T.card = S.card + menus.length := by
  induction h with
  | nil S => simp [hS]
  | @cons S B bs T x hx hf tail ih =>
    have hnew : insert x S ⊆ U :=
      Finset.insert_subset_iff.mpr ⟨hmenus B (by simp) hx, hS⟩
    obtain ⟨hi, hT, he⟩ := ih hnew (fun C hC ↦ hmenus C (by simp [hC]))
    refine ⟨(Finset.subset_insert x S).trans hi, hT, ?_⟩
    rw [Finset.card_insert_of_notMem hf] at he
    simp only [List.length_cons]
    omega

/-- The exact robust cutoff is occupied sites plus remaining menus. -/
theorem greedy {ι : Type} [DecidableEq ι] (S : Finset ι)
    (menus : List (Finset ι))
    (h : ∀ B ∈ menus, S.card + menus.length ≤ B.card) :
    ∃ T, Allocation S menus T := by
  induction menus generalizing S with
  | nil => exact ⟨S, Allocation.nil S⟩
  | cons B bs ih =>
    have hBig := h B (by simp)
    have hnot : ¬ B ⊆ S := by
      intro hsub
      have hk := Finset.card_le_card hsub
      simp only [List.length_cons] at hBig
      omega
    change ¬ (∀ x ∈ B, x ∈ S) at hnot
    push Not at hnot
    obtain ⟨x, hx, hxf⟩ := hnot
    have htail : ∀ C ∈ bs, (insert x S).card + bs.length ≤ C.card := by
      intro C hc
      have hC := h C (by simp [hc])
      rw [Finset.card_insert_of_notMem hxf]
      simp only [List.length_cons] at hC
      omega
    obtain ⟨T, hT⟩ := ih (insert x S) htail
    exact ⟨T, Allocation.cons x hx hxf hT⟩

/-- Reserve two distinct sites and a disjoint hard Hall seed, then place
the two phases. Phase two needs 2K-2, not 2K-1. -/
theorem allocate_after_hall {ι : Type} [DecidableEq ι]
    (R H U : Finset ι) (first second : List (Finset ι)) (K : ℕ)
    (hK : 2 ≤ K) (hR : R.card = 2) (hRH : Disjoint R H)
    (h0 : R ∪ H ⊆ U)
    (hcount : H.card + first.length ≤ K - 2)
    (hparts : second.length ≤ first.length)
    (hF : ∀ B ∈ first, B ⊆ U ∧ K ≤ B.card)
    (hS : ∀ B ∈ second, B ⊆ U ∧ 2*K-2 ≤ B.card) :
    ∃ T V, Allocation (R ∪ H) first T ∧ Allocation T second V ∧
      R ∪ H ⊆ V ∧ V ⊆ U ∧
      V.card = 2 + H.card + first.length + second.length := by
  have hcard : (R ∪ H).card = 2 + H.card := by
    rw [Finset.card_union_of_disjoint hRH, hR]
  obtain ⟨T, ht⟩ := greedy (R ∪ H) first (fun B hB ↦ by
    have h := (hF B hB).2
    omega)
  obtain ⟨h0T, hTU, hTc⟩ := allocation_facts ht h0 (fun B hB ↦ (hF B hB).1)
  obtain ⟨V, hv⟩ := greedy T second (fun B hB ↦ by
    have h := (hS B hB).2
    omega)
  obtain ⟨hTV, hVU, hVc⟩ := allocation_facts hv hTU (fun B hB ↦ (hS B hB).1)
  exact ⟨T, V, ht, hv, h0T.trans hTV, hVU, by omega⟩

/-- Arithmetic budget does not count a rank-at-most-two row in either
greedy phase. The three low-row counts denote 0, 1, and 2 deferred blocks. -/
theorem budget_of_rows (n hard onlyFirst dual low0 low1 low2 pend : ℕ)
    (hrows : n = 2 + hard + onlyFirst + dual + low0 + low1 + low2)
    (hpend : pend ≤ hard + onlyFirst + low1 + 2*low2) :
    2 + hard + (onlyFirst+dual) + dual + pend ≤ 2*n-2 := by
  omega

/-- Product endpoint conditional on the supplied hard Hall seed and literal
charge caps. Uses the signed product repair integrated in #1500. -/
theorem cover (A : Finset ℕ) (L : ℤ) (M W K : ℕ)
    (R H : Finset ℤ) (first second : List (Finset ℤ))
    (hK : 2 ≤ K) (hR : R.card = 2) (hRH : Disjoint R H)
    (h0 : R ∪ H ⊆ signedSites L W)
    (hcount : H.card + first.length ≤ K - 2)
    (hparts : second.length ≤ first.length)
    (hF : ∀ B ∈ first, B ⊆ signedSites L W ∧ K ≤ B.card)
    (hS : ∀ B ∈ second, B ⊆ signedSites L W ∧ 2*K-2 ≤ B.card)
    (hW : M ≤ W) (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (pending : ℕ → ℕ)
    (hbudget : 2 + H.card + first.length + second.length +
        (∑ p ∈ (∏ x ∈ A, x).primeFactors, pending p) ≤ 2*A.card-2)
    (hcap : ∀ T V, Allocation (R ∪ H) first T → Allocation T second V →
      ∀ p ∈ (∏ x ∈ A, x).primeFactors, ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) V t + pending p*t) :
    ∃ X ⊆ signedSites L W, X.card ≤ 2*A.card-2 ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨T, V, ht, hv, _, hvU, hvC⟩ :=
    allocate_after_hall R H (signedSites L W) first second K hK hR hRH
      h0 hcount hparts hF hS
  obtain ⟨B, hbU, hbC, hbDv⟩ := Erdos708.PendingProduct.exists_signed_product_of_pending
    A V L M W pending hW hA hvU (hcap T V ht hv)
  refine ⟨V ∪ B, Finset.union_subset hvU (hbU.trans Finset.sdiff_subset), ?_, hbDv⟩
  have hu := Finset.card_union_le V B
  omega

end Erdos708.FiniteHallGreedy
