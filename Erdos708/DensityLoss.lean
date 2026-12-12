module
public import Erdos708.ShortBlock

@[expose] public section

set_option warningAsError true
namespace Erdos708.Density
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.ShortBlock

def primes (A : Finset ℕ) := (∏ x ∈ A, x).primeFactors

def hits (V : Finset ℤ) (q : ℕ) := V.filter (fun y ↦ (q:ℤ) ∣ y)

/-- Worst positive layer deficit on a base. This is the exact number
of fresh sites for separate layer restoration, not the possibly lower
budget obtained from truncated exponent sums alone. -/
def loss (A : Finset ℕ) (V : Finset ℤ) (p : ℕ) :=
  (layers A p).sup (fun j ↦ demand A (p^j) - (hits V (p^j)).card)

def Paid (A : Finset ℕ) (V : Finset ℤ) (p : ℕ) :=
  ∀ j ∈ layers A p, demand A (p^j) ≤ (hits V (p^j)).card

theorem loss_le (A : Finset ℕ) (V : Finset ℤ) (p k : ℕ) :
    loss A V p ≤ k ↔
    ∀ j ∈ layers A p, demand A (p^j) ≤ (hits V (p^j)).card + k := by
  simp only [loss,Finset.sup_le_iff,Nat.sub_le_iff_le_add']

theorem mono {V U : Finset ℤ} (h : V ⊆ U) (q : ℕ) : hits V q ⊆ hits U q :=
  filter_subset_filter _ h

/-- A top-k choice made by repeatedly taking a deepest remaining hit. -/
theorem deepest (w : ℤ → ℕ) (F : Finset ℤ) (k : ℕ) (hk : k ≤ F.card) :
    ∃ T ⊆ F, T.card = k ∧ ∀ x ∈ T, ∀ y ∈ F \ T, w y ≤ w x := by
  induction k generalizing F with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,hmax⟩ := exists_max_image F w (card_pos.mp (by omega))
    obtain ⟨B,hB,hc,ht⟩ := ih (F.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hnot : x ∉ B := fun h ↦ notMem_erase _ _ (hB h)
    refine ⟨insert x B,insert_subset hx (hB.trans (erase_subset _ _)),?_,?_⟩
    · rw [card_insert_of_notMem hnot,hc]
    · intro a ha y hy
      obtain ⟨hyF,hn⟩ := mem_sdiff.mp hy
      rcases mem_insert.mp ha with rfl|ha
      · exact hmax y hyF
      · exact ht a ha y (mem_sdiff.mpr ⟨mem_erase.mpr
          ⟨fun he ↦ hn (mem_insert.mpr (Or.inl he)),hyF⟩,fun hb ↦ hn (mem_insert_of_mem hb)⟩)

theorem exact_loss (A : Finset ℕ) (V : Finset ℤ) (z : ℤ) (W p k : ℕ)
    (hp : Nat.Prime p) (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W)
    :
    (∃ T ⊆ signedSites z W \ V, T.card ≤ k ∧ Paid A (V ∪ T) p) ↔ loss A V p ≤ k := by
  rw [loss_le]
  constructor
  · rintro ⟨T,_,ht,hpay⟩ j hj
    have hsub : hits (V ∪ T) (p^j) ⊆ hits V (p^j) ∪ T := by
      intro x hx
      obtain ⟨h,hd⟩ := mem_filter.mp hx
      rcases mem_union.mp h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨h,hd⟩)
      · exact mem_union_right _ h
    exact (hpay j hj).trans ((card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left ht _)))
  intro h
  let F := signedSites z W \ V
  let w := signedHeight p (sourceDepth A p)
  obtain ⟨T,ht,hc,htop⟩ := deepest w F (min k F.card) (min_le_right _ _)
  refine ⟨T,ht,hc.le.trans (min_le_left _ _),?_⟩
  intro j hj
  have hd := (mem_Icc.mp hj).2
  have hall : demand A (p^j) ≤ (hits (signedSites z W) (p^j)).card :=
    signed_multiples_dominate A W W _ z hA le_rfl (pow_pos hp.pos _)
  by_cases hfull : hits (signedSites z W) (p^j) ⊆ hits (V ∪ T) (p^j)
  · exact hall.trans (card_le_card hfull)
  obtain ⟨y,hy,hout⟩ := not_subset.mp hfull
  obtain ⟨hys,hydiv⟩ := mem_filter.mp hy
  have hnot : y ∉ V ∪ T := fun h ↦ hout (mem_filter.mpr ⟨h,hydiv⟩)
  have hyf : y ∈ F \ T := mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨hys,fun h ↦ hnot (mem_union_left _ h)⟩,fun h ↦ hnot (mem_union_right _ h)⟩
  have hlt : T.card < F.card := card_lt_card (ssubset_iff_of_subset ht |>.mpr
    ⟨y,(mem_sdiff.mp hyf).1,(mem_sdiff.mp hyf).2⟩)
  have hsub : hits V (p^j) ∪ T ⊆ hits (V ∪ T) (p^j) := by
    apply union_subset (mono subset_union_left _)
    intro x hx
    have hyw := (signedHeight_layer_iff p _ _ y hp hd).mpr hydiv
    exact mem_filter.mpr ⟨mem_union_right _ hx,
      (signedHeight_layer_iff p _ _ x hp hd).mp (hyw.trans (htop x hx y hyf))⟩
  have hdis : Disjoint (hits V (p^j)) T := disjoint_left.mpr
    (fun _ hx hxt ↦ (mem_sdiff.mp (ht hxt)).2 (mem_filter.mp hx).1)
  apply le_trans _ (card_le_card hsub)
  rw [card_union_of_disjoint hdis,show T.card = k by omega]
  exact h j hj

end Erdos708.Density
