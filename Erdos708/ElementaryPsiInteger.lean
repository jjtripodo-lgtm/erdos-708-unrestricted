module
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


set_option warningAsError true

namespace Erdos708.ElementaryPsi
open Finset

/-- This is Mathlib's Chebyshev.lcmUpto, defined here to keep the
integer certificate independent of all analytic imports. -/
def lcmUpto (n : ℕ) : ℕ := (Icc 1 n).lcm id

theorem lcmUpto_ne_zero (n : ℕ) : lcmUpto n ≠ 0 := by
  simp [lcmUpto]

theorem lcmUpto_factorization (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (lcmUpto n).factorization p = p.log n := by
  rw [lcmUpto, Finset.factorization_lcm (fun _ _ ↦ by grind)]
  have hp1 := hp.one_lt
  refine le_antisymm ?_ ?_
  · simp only [Finset.sup_le_iff, mem_Icc, and_imp]
    exact fun m _ h ↦ Nat.le_log_of_pow_le hp1
      ((Nat.le_of_dvd (by grind) (Nat.ordProj_dvd m p)).trans h)
  by_cases hn : p ≤ n
  · have hpw := Nat.pow_log_le_self p (x := n) (lt_of_lt_of_le hp.pos hn).ne'
    grw [← le_sup (b := p ^ p.log n) (by grind)]
    simp [hp]
  · simp [Nat.log_of_lt (Nat.lt_of_not_ge hn)]

/-- A prime power in the upper half creates a carry in the
central binomial coefficient. At most one new layer occurs. -/
theorem log_le_log_add_choose {n m p : ℕ} (hp : p.Prime)
    (hm : m ≤ n) (hb : n ≤ 2*m) :
    p.log n ≤ p.log m + (n.choose m).factorization p := by
  by_cases he : p.log n ≤ p.log m
  · exact he.trans (Nat.le_add_right _ _)
  have hmn : 0 < n := by
    by_contra! hn
    have : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    simp at he
  let k := p.log n
  have hkn : p^k ≤ n := Nat.pow_log_le_self _ hmn.ne'
  have hmk : m < p^k := by
    exact Nat.lt_pow_of_log_lt hp.one_lt (Nat.lt_of_not_ge he)
  have hbig : n < p ^ (p.log m + 2) := by
    have h1 : m < p ^ (p.log m+1) := Nat.lt_pow_succ_log_self hp.one_lt _
    have h2 := Nat.mul_lt_mul_of_pos_left h1 (by decide : 0 < (2:ℕ))
    have h3 := Nat.mul_le_mul_right (p ^ (p.log m+1)) hp.two_le
    calc
      n ≤ 2*m := hb
      _ < 2 * p ^ (p.log m+1) := h2
      _ ≤ p * p ^ (p.log m+1) := h3
      _ = p ^ (p.log m+2) := (pow_succ' _ _).symm
  have hcap : p.log n < p.log m + 2 := Nat.log_lt_of_lt_pow hmn.ne' hbig
  have hk0 : 0 < k := by change 0 < p.log n; omega
  have hmem : k ∈ (Ico 1 (k+1)).filter (fun i ↦ p^i ≤ m % p^i + (n-m) % p^i) := by
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨hk0, Nat.lt_succ_self _⟩, ?_⟩
    rw [Nat.mod_eq_of_lt hmk, Nat.mod_eq_of_lt (by omega : n-m < p^k)]
    omega
  have hC : 1 ≤ (n.choose m).factorization p := by
    rw [Nat.factorization_choose hp hm (show p.log n < k+1 from Nat.lt_succ_self _)]
    exact card_pos.mpr ⟨_,hmem⟩
  omega

theorem lcm_dvd_mid_binomial {n m : ℕ} (hm : m ≤ n) (hb : n ≤ 2*m) :
    lcmUpto n ∣ lcmUpto m * n.choose m := by
  have hcn : n.choose m ≠ 0 := (Nat.choose_pos hm).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (lcmUpto_ne_zero n)
      (Nat.mul_ne_zero (lcmUpto_ne_zero m) hcn)]
  intro p hp
  rw [Nat.factorization_mul (lcmUpto_ne_zero m) hcn, Finsupp.add_apply,
    lcmUpto_factorization _ hp, lcmUpto_factorization _ hp]
  exact log_le_log_add_choose hp hm hb

set_option exponentiation.threshold 50000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem psi_integer_small :
    ∀ n : Fin 126, lcmUpto n.val ^ 125 ≤ 2 ^ (252*n.val) := by
  decide +kernel

/-- Unconditional integer certificate for a uniform explicit
Chebyshev bound, using only central binomial coefficients. -/
theorem psi_integer (n : ℕ) : lcmUpto n ^ 125 ≤ 2 ^ (252*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 126
    · exact psi_integer_small ⟨n,hn⟩
    let m := (n+1)/2
    have hm : m ≤ n := by omega
    have hml : m < n := by omega
    have h2 : n ≤ 2*m := by omega
    have bd := Nat.le_of_dvd (Nat.mul_pos
      (Nat.pos_of_ne_zero (lcmUpto_ne_zero m)) (Nat.choose_pos hm))
      (lcm_dvd_mid_binomial hm h2)
    have hc : (n.choose m)^125 ≤ (2^n)^125 :=
      Nat.pow_le_pow_left (Nat.choose_le_two_pow n m) _
    calc
      lcmUpto n ^ 125 ≤ (lcmUpto m * n.choose m) ^ 125 := Nat.pow_le_pow_left bd _
      _ = lcmUpto m ^ 125 * (n.choose m)^125 := mul_pow _ _ _
      _ ≤ 2^(252*m) * (2^n)^125 := Nat.mul_le_mul (ih _ hml) hc
      _ = 2^(252*m+n*125) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2^(252*n) := Nat.pow_le_pow_right (by decide) (by omega)


end Erdos708.ElementaryPsi
