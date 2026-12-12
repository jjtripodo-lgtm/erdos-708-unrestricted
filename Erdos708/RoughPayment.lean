module
public import Erdos708.DoublePrefix

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem

noncomputable def pairProducts (p N : ℕ) :=
  (Icc 1 N).filter (fun b ↦
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p < r ∧ r < s ∧ r*s = b)

noncomputable def largePrimes (p N : ℕ) :=
  (Icc 1 N).filter (fun b ↦ b.Prime ∧ p < b)

variable {p N b : ℕ}

theorem short_subset (h : N ≤ p^3) : twoLarge p N ⊆ pairProducts p N := by
  intro b hb
  obtain ⟨hv,hrough,r,s,hr,hs,hl,hu,he,hd,hd'⟩ := mem_filter.mp hb
  obtain ⟨hb',hw⟩ := mem_Icc.mp hv
  have hmul := (Nat.coprime_primes hr hs).mpr he
  obtain ⟨k,hk⟩ := hmul.mul_dvd_of_dvd_of_dvd hd hd'
  have hk1 : k = 1 := by
    by_contra hk'
    obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd hk'
    have hqb : q ∣ b := hk.symm ▸ dvd_mul_of_dvd_right hdiv (r*s)
    have ht : p < q := lt_of_not_ge (fun hle ↦ hrough _ hq hle hqb)
    have hkpos : 0 < k := Nat.pos_of_ne_zero (fun he ↦ by simp [he] at hk; omega)
    have ht' := ht.trans_le (Nat.le_of_dvd hkpos hdiv)
    have hf : p^3 < b := by
      rw [hk,pow_succ,sq]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hl hu) ht'
    exact (not_lt_of_ge (hw.trans h)) hf
  rw [hk1,mul_one] at hk
  refine mem_filter.mpr ⟨hv,?_⟩
  rcases lt_or_gt_of_ne he with he|he
  · exact ⟨r,s,hr,hs,hl,he,hk.symm⟩
  · exact ⟨s,r,hs,hr,hu,he,(mul_comm _ _).trans hk.symm⟩

theorem misses_primes (p N : ℕ) : Disjoint (twoLarge p N) (largePrimes p N) := by
  apply disjoint_left.mpr
  intro b hb hq
  obtain ⟨_,_,r,s,hr,hs,_,_,he,hd,hd'⟩ := mem_filter.mp hb
  have hp := (mem_filter.mp hq).2.1
  exact he (((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).trans
    ((Nat.prime_dvd_prime_iff_eq hs hp).mp hd').symm)

theorem positive_supply (p N : ℕ) :
    (twoLarge p N).card + (largePrimes p N).card ≤ (survivors p N 1).card := by
  rw [← card_union_of_disjoint (misses_primes p N)]
  apply card_le_card_of_injOn (fun b : ℕ ↦ (b:ℤ))
  · intro b hb
    have h : b ∈ Icc 1 N ∧ ∀ q : ℕ, q.Prime → q ≤ p → ¬q ∣ b := by
      rcases mem_union.mp (mem_coe.mp hb) with h|h
      · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
      · obtain ⟨hv,hb',hl⟩ := mem_filter.mp h
        refine ⟨hv,fun q hq hu hd ↦ ?_⟩
        have := (Nat.prime_dvd_prime_iff_eq hq hb').mp hd
        omega
    obtain ⟨hl,hu⟩ := mem_Icc.mp h.1
    change (b:ℤ) ∈ survivors p N 1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
      fun q hq ht hd ↦ h.2 _ hq ht (Int.natCast_dvd_natCast.mp hd)⟩
  · intro x _ y _ he
    exact Int.ofNat_injective he

theorem two_survivors (N : ℕ) (z : ℤ) :
    (twoLarge 2 N).card ≤ (survivors 2 N z).card := by
  obtain ⟨u,hl,hu,he⟩ : ∃ u : ℤ, z-2 ≤ u ∧ u ≤ z-1 ∧ 2 ∣ u := by
    by_cases h : 2 ∣ z-1
    · exact ⟨z-1,by omega,le_rfl,h⟩
    · exact ⟨z-2,le_rfl,by omega,by omega⟩
  apply card_le_card_of_injOn (fun b : ℕ ↦ (b:ℤ)+u)
  · intro b hb
    obtain ⟨hv,hrough,r,_,hr,_,_,_,_,hd,_⟩ := mem_filter.mp (mem_coe.mp hb)
    obtain ⟨hb',hw⟩ := mem_Icc.mp hv
    have h2 := hr.two_le.trans (Nat.le_of_dvd hb' hd)
    change (b:ℤ)+u ∈ survivors 2 N z
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    intro q hq ht hd'
    have heq : q = 2 := le_antisymm ht hq.two_le
    subst q
    apply hrough _ hq ht
    change (2:ℤ) ∣ (b:ℤ)+u at hd'
    exact Int.natCast_dvd_natCast.mp (by omega)
  · intro x _ y _ heq
    exact Int.ofNat_injective (add_right_cancel heq)

theorem rough_of_payment
    (hs : ∀ p : ℕ, p.Prime → 2 < p → ∀ N : ℕ, p^2 < N → N ≤ p^3 →
      ∀ z : ℤ, (pairProducts p N).card ≤ (survivors p N z).card)
    (hl : ∀ p : ℕ, p.Prime → 2 < p → ∀ N : ℕ, p^3 ≤ N →
      ∀ z : ℤ, (survivors p N 1).card ≤ (survivors p N z).card + (largePrimes p N).card) :
    RoughComparison := by
  intro p hp N hw z
  rcases hp.two_le.eq_or_lt with he | h
  · subst p; exact two_survivors N z
  rcases le_total N (p^3) with hv | hv
  · exact (card_le_card (short_subset hv)).trans (hs p hp h N hw hv z)
  exact Nat.le_of_add_le_add_right ((positive_supply p N).trans (hl p hp h N hv z))

end Problem
end Erdos708.Double
