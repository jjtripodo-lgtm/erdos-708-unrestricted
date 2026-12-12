module
public import Erdos708.DoubleReady

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner

open scoped Classical
namespace Problem
variable (P : Problem)


def deferred (A : Finset ℕ) (p : ℕ) :=
  ((A \ P.R).filter (fun a ↦ p ∈ a.primeFactors)).card

variable {P} {A : Finset ℕ} {f : ℕ → ℤ} {π : ℕ × Bool → ℕ × Bool}
  {g : ℕ × Bool → ℤ × ℕ}

theorem budget (hR : P.R ⊆ A) (hlo : ∀ a ∈ A \ P.R, a.primeFactors.card ≤ 2) :
    (P.layout f π g).I.card + (∑ p ∈ primes A, P.deferred A p) ≤ 2*A.card := by
  have he : (∑ p ∈ primes A, P.deferred A p) =
      ∑ a ∈ A \ P.R, ((primes A).filter (fun p ↦ p ∈ a.primeFactors)).card := by
    simp only [deferred,card_eq_sum_ones,sum_filter]
    exact sum_comm
  have hl : ∀ a ∈ A \ P.R, ((primes A).filter (fun p ↦ p ∈ a.primeFactors)).card ≤ 2 := by
    intro a ha
    exact (card_le_card (show (primes A).filter (fun p ↦ p ∈ a.primeFactors) ⊆
      a.primeFactors from fun _ h ↦ (mem_filter.mp h).2)).trans (hlo _ ha)
  rw [he]
  have hg := sum_le_sum hl
  rw [sum_const_nat (m := 2) (fun _ _ ↦ rfl),card_sdiff_of_subset hR] at hg
  have hh : (P.layout f π g).I.card = P.R.card * 2 := twin_card _
  have := card_le_card hR
  omega

theorem balance (ha : ∀ a ∈ A, 0 < a) (hπ : (twin P.R).image π = twin P.R) :
    (P.layout f π g).balance A (P.deferred A) := by
  intro p hp j hj
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < j := (mem_Icc.mp hj).1
  let L := P.layout f π g
  let T := L.tops p j
  let B := L.lower p j
  let E := (A \ P.R).filter (fun a ↦ p ∈ a.primeFactors)
  have hs : A.filter (fun a ↦ p^j ∣ a) ⊆
      (T.image π).image Prod.fst ∪ B.image Prod.fst ∪ E := by
    intro a h
    obtain ⟨hA,hd⟩ := mem_filter.mp h
    have hm := Nat.mem_primeFactors.mpr
      ⟨hpr,(dvd_pow_self _ hpos.ne').trans hd,(ha _ hA).ne'⟩
    have hl := (hpr.pow_dvd_iff_le_factorization (ha _ hA).ne').mp hd
    by_cases hr : a ∈ P.R
    · apply mem_union_left
      by_cases ho : ∃ b, P.own (a,b) = p
      · obtain ⟨b,hb⟩ := ho
        have hi : (a,b) ∈ (twin P.R).image π := by rw [hπ]; exact mem_twin.mpr hr
        obtain ⟨i,hi,he⟩ := mem_image.mp hi
        apply mem_union_left
        refine mem_image.mpr ⟨(a,b),mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,he⟩,rfl⟩
        change P.own (π i) = p ∧ j ≤ (π i).1.factorization (P.own (π i))
        rw [he,hb]
        exact ⟨rfl,hl⟩
      · have hleft : p ∈ P.left a := by
          apply mem_sdiff.mpr
          refine ⟨hm,?_⟩
          simp only [mem_insert,mem_singleton]
          exact fun h ↦ h.elim (fun e ↦ ho ⟨false,e.symm⟩) (fun e ↦ ho ⟨true,e.symm⟩)
        apply mem_union_right
        refine mem_image.mpr ⟨(a,P.clr p),mem_filter.mpr ⟨mem_twin.mpr hr,?_⟩,rfl⟩
        change j ≤ P.layer (a,P.clr p) p
        simp [layer,hleft,hl]
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hA,hr⟩,hm⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ le_rfl
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans card_image_le) card_image_le)

/-- Signed two-for-one theorem from two count inequalities.
No placement, augmentation or transportation hypothesis remains. -/
theorem cover {z : ℤ} {W : ℕ} (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W)
    (hR : P.R ⊆ A) (hlo : ∀ a ∈ A \ P.R, a.primeFactors.card ≤ 2)
    (hf : P.FullQuota (signedSites z W)) (ho : P.OwnerQuota (signedSites z W)) :
    ∃ X ⊆ signedSites z W, X.card ≤ 2*A.card ∧
      (∀ p ∈ primes A, Paid A X p) ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨f,π,g,hπ,v,h⟩ := build hf ho
  obtain ⟨X,hX,_,hc,hpay,hd⟩ := Layout.cover hA v h
    (balance (fun a ha ↦ (hA a ha).1) hπ) (budget hR hlo)
  exact ⟨X,hX,hc,hpay,hd⟩


end Problem
end Erdos708.Double

