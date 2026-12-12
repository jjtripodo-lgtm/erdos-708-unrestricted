module
public import Erdos708.MangoldtReal

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


open ArithmeticFunction

def primeList (n : ℕ) := (Icc 1 n).filter Nat.Prime
def powers (n p : ℕ) := (Icc 1 (p.log n)).image (fun e ↦ p^e)

theorem mem_powers {p n a : ℕ} (hp : p.Prime) :
    a ∈ powers n p ↔ a ≤ n ∧ ∃ e : ℕ, 0 < e ∧ p^e = a := by
  constructor
  · intro ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨hl,hu⟩ := mem_Icc.mp he
    by_cases hn : n = 0
    · subst n
      simp at hu
      omega
    exact ⟨Nat.pow_le_of_le_log hn hu,e,hl,rfl⟩
  rintro ⟨hu,e,he,rfl⟩
  exact mem_image.mpr ⟨e,mem_Icc.mpr ⟨he,Nat.le_log_of_pow_le hp.one_lt hu⟩,rfl⟩

theorem unique_base {p q n a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : a ∈ powers n p) (h' : a ∈ powers n q) : p = q := by
  obtain ⟨_,e,he,rfl⟩ := (mem_powers hp).mp h
  obtain ⟨_,f,_,hf⟩ := (mem_powers hq).mp h'
  have hd : p ∣ q^f := hf.symm ▸ dvd_pow_self _ he.ne'
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)

/-- Weighted regrouping by complete prime-power stamps, with no
multiplicity from either the prime or exponent enumeration. -/
theorem mangoldt_stamps (n : ℕ) (w : ℕ → ℝ) :
    (∑ m ∈ Icc 1 n, vonMangoldt m * w m) =
      ∑ p ∈ primeList n, ∑ e ∈ Icc 1 (p.log n), Real.log p * w (p^e) := by
  let U := (primeList n).biUnion (powers n)
  have hs : U ⊆ Icc 1 n := by
    intro a ha
    obtain ⟨p,hp,hm⟩ := mem_biUnion.mp ha
    have hh := (mem_filter.mp hp).2
    obtain ⟨hl,e,_,rfl⟩ := (mem_powers hh).mp hm
    exact mem_Icc.mpr ⟨pow_pos hh.pos e,hl⟩
  have hz : ∀ m ∈ Icc 1 n, m ∉ U → vonMangoldt m * w m = 0 := by
    intro m hm hn
    apply mul_eq_zero_of_left
    rw [vonMangoldt_eq_zero_iff,isPrimePow_nat_iff]
    rintro ⟨p,e,hp,he,rfl⟩
    have hmn := (mem_Icc.mp hm).2
    have hpn := (Nat.le_of_dvd (pow_pos hp.pos e) (dvd_pow_self p he.ne')).trans hmn
    exact hn (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hpn⟩,hp⟩,
      (mem_powers hp).mpr ⟨hmn,e,he,rfl⟩⟩)
  have hd : (primeList n : Set ℕ).PairwiseDisjoint (powers n) := by
    intro p hp q hq hn
    apply disjoint_left.mpr
    exact fun _ h h' ↦ hn (unique_base (mem_filter.mp (mem_coe.mp hp)).2
      (mem_filter.mp (mem_coe.mp hq)).2 h h')
  rw [←sum_subset hs hz]
  unfold U
  rw [sum_biUnion hd]
  apply sum_congr rfl
  intro p hp
  have hpr := (mem_filter.mp hp).2
  unfold powers
  rw [sum_image (Nat.pow_right_injective hpr.two_le).injOn]
  apply sum_congr rfl
  intro e he
  rw [vonMangoldt_apply_pow (show e ≠ 0 from Nat.ne_of_gt (mem_Icc.mp he).1),
    vonMangoldt_apply_prime hpr]


end
end Erdos708.FloorKernels

