module
public import Erdos708.MertensTent
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

set_option warningAsError true
namespace Erdos708.Mertens
open Finset FloorKernels ArithmeticFunction
open scoped Classical ArithmeticFunction
noncomputable section

def B (z : ℝ) := ∑ n ∈ rows z, Λ n / n
def mass (y z : ℝ) := ∑ n ∈ cells (primes y) z, Λ n / n

variable {p n : ℕ} {x y z : ℝ}

theorem mangoldt_power (hp : Nat.Prime p) (hd : p ∣ n) (hn : Λ n ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ p^k = n := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hn)
  have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨k,hk,by rw [he]⟩

theorem successive (hp : Nat.Prime p) {j : ℕ} (h : n < j)
    (hn : Λ n ≠ 0) (hj : Λ j ≠ 0) (hd : p ∣ n) (he : p ∣ j) :
    2*n ≤ j := by
  obtain ⟨k,_,rfl⟩ := mangoldt_power hp hd hn
  obtain ⟨l,_,rfl⟩ := mangoldt_power hp he hj
  have hkl : k < l := by
    by_contra! h'
    exact (not_le_of_gt h) (pow_le_pow_right₀ hp.one_le h')
  calc
    2*p^k ≤ p*p^k := Nat.mul_le_mul_right _ hp.two_le
    _ = p^(k+1) := (pow_succ' p k).symm
    _ ≤ p^l := pow_le_pow_right₀ hp.one_le hkl

/-- A finite support version of the missing geometric tail. -/
theorem power_tail (hp : Nat.Prime p) (S : Finset ℕ) (hy : 0 < y)
    (hs : ∀ n ∈ S, Λ n ≠ 0 → p ∣ n ∧ y < (n:ℝ)) :
    ∑ n ∈ S, Λ n / n ≤ 2*Real.log p/y := by
  have hl := Real.log_nonneg (p_pos hp).le
  induction S using Finset.induction_on_min generalizing y with
  | empty => rw [sum_empty]; positivity
  | insert n S hm ih =>
    have hnot : n ∉ S := fun h => (lt_irrefl n) (hm n h)
    rw [sum_insert hnot]
    by_cases hn : Λ n = 0
    · rw [hn,zero_div,zero_add]
      exact ih hy (fun _ h => hs _ (mem_insert_of_mem h))
    obtain ⟨hd,hu⟩ := hs n (mem_insert_self _ _) hn
    have ha : Λ n = Real.log p := by
      obtain ⟨k,hk,rfl⟩ := mangoldt_power hp hd hn
      rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp]
    have h1 : Λ n / n ≤ Real.log p/y := by
      rw [ha]
      exact div_le_div_of_nonneg_left hl hy hu.le
    have h2 : ∑ j ∈ S, Λ j / j ≤ 2*Real.log p/(2*y) := by
      apply ih (by positivity)
      intro j hj hne
      have hpd := (hs j (mem_insert_of_mem hj) hne).1
      have h3 := successive hp (hm j hj) hn hne hd hpd
      have h4 : (2:ℝ)*n ≤ j := by exact_mod_cast h3
      exact ⟨hpd, by linarith⟩
    rw [show 2*Real.log p/(2*y) = Real.log p/y by field_simp] at h2
    rw [mul_div_assoc]
    linarith

theorem primes_sum (hm : MassBound (fun n => Λ n) 1.4) (hy : 0 < y) :
    (∑ p ∈ primes y, Real.log p) ≤ 1.4*y := by
  calc
    _ = ∑ p ∈ primes y, Λ p := sum_congr rfl
      (fun p h => (vonMangoldt_apply_prime (listed _ p h)).symm)
    _ ≤ ∑ n ∈ rows y, Λ n := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ _ := hm y hy

theorem bad_bound (hm : MassBound (fun n => Λ n) 1.4) (hy : 0 < y)
    (S : Finset ℕ) (hs : ∀ n ∈ S, y < (n:ℝ) ∧ ¬free (primes y) n) :
    ∑ n ∈ S, Λ n/n ≤ 2.8 := by
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ primes y, if p ∣ n then Λ n/n else 0 := by
      apply sum_le_sum
      intro n hn
      have hb := (hs n hn).2
      unfold free at hb
      push Not at hb
      obtain ⟨q,hq,hd⟩ := hb
      have hl : 0 ≤ Λ n/n := div_nonneg vonMangoldt_nonneg (by positivity)
      have hr := single_le_sum (f:=fun p => if p ∣ n then Λ n/n else 0)
        (fun p _ => by split <;> simp [hl]) hq
      simpa only [ite_eq_left hd] using hr
    _ ≤ ∑ p ∈ primes y, 2*Real.log p/y := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      rw [← sum_filter]
      apply power_tail (listed _ p hp) _ hy
      intro n hn _
      exact ⟨(mem_filter.mp hn).2,(hs n (mem_filter.mp hn).1).1⟩
    _ ≤ _ := by
      simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
      rw [← div_eq_mul_inv, div_le_iff₀ hy]
      linarith [primes_sum hm hy]

theorem mass_small (hy : 1 ≤ y) (hz : 0 ≤ z) (hle : z ≤ y) : mass y z = 0 := by
  apply sum_eq_zero
  intro n hn
  obtain ⟨hn0,hn',hF⟩ := (mem_cells hz).mp hn
  rw [free_cut hy hn0 (hn'.trans hle) hF,vonMangoldt_apply_one,zero_div]

theorem mass_split (hm : MassBound (fun n => Λ n) 1.4) (hy : 1 ≤ y) (hz : y ≤ z) :
    B z - B y - 2.8 ≤ mass y z ∧ mass y z ≤ B z - B y := by
  have hy' := zero_lt_one.trans_le hy
  have hz' := hy'.le.trans hz
  let S := rows z \ rows y
  have hS : rows y ⊆ rows z := by
    intro n hn
    obtain ⟨h,h'⟩ := (row_mem hy'.le).mp hn
    exact (row_mem hz').mpr ⟨h,h'.trans hz⟩
  have hs : ∑ n ∈ S, Λ n/n = B z-B y := by
    rw [eq_sub_iff_add_eq]
    exact sum_sdiff hS
  have ht : mass y z = ∑ n ∈ S with free (primes y) n, Λ n/n := by
    symm
    apply sum_subset (filter_subset_filter _ (sdiff_subset))
    intro n hn hn'
    obtain ⟨hn1,hf⟩ := mem_filter.mp hn
    have hny : n ∈ rows y := by
      by_contra h
      exact hn' (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn1,h⟩,hf⟩)
    obtain ⟨hpos,hny'⟩ := (row_mem hy'.le).mp hny
    rw [free_cut hy hpos hny' hf,vonMangoldt_apply_one,zero_div]
  have hb := bad_bound hm hy' (S.filter (fun n => ¬free (primes y) n)) (by
    intro n hn
    obtain ⟨hsn,hf⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hsn
    refine ⟨?_,hf⟩
    by_contra! h
    exact h2 ((row_mem hy'.le).mpr ⟨((row_mem hz').mp h1).1,h⟩))
  have hp : 0 ≤ ∑ n ∈ S with ¬free (primes y) n, Λ n/n :=
    sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
  have hq := sum_filter_add_sum_filter_not S (free (primes y)) (fun n => Λ n/n)
  rw [← ht,hs] at hq
  constructor <;> linarith

end
end Erdos708.Mertens
