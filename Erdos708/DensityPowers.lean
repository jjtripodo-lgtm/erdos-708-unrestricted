module
public import Erdos708.ClockSieve
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Filter Topology
noncomputable section

namespace DensityTail

def box (N m : ℕ) := ((range (N+1)).filter Nat.Prime) ×ˢ (range m)
def power (u : ℕ × ℕ) := u.1^(u.2+1)
def powers (N m : ℕ) := (box N m).image power
def term (a : ℕ → ℝ) (n : ℕ) : ℝ := a n / (n * Real.log n)

variable {N m n p : ℕ} {a : ℕ → ℝ}

theorem mem_box {u : ℕ × ℕ} :
    u ∈ box N m ↔ u.1 ≤ N ∧ u.1.Prime ∧ u.2 < m := by
  simp [box,and_assoc]

theorem power_inj (N m : ℕ) : Set.InjOn power ↑(box N m) := by
  intro u hu v hv h
  have hp := (mem_box.mp hu).2.1
  have hq := (mem_box.mp hv).2.1
  unfold power at h
  have he := congrArg Nat.minFac h
  rw [hp.pow_minFac (Nat.succ_ne_zero _),hq.pow_minFac (Nat.succ_ne_zero _)] at he
  rw [he] at h
  exact Prod.ext he (Nat.succ.inj (Nat.pow_right_injective hq.two_le h))

theorem covers (hm : N ≤ m) (hn : n ≤ N) (hpow : IsPrimePow n) : n ∈ powers N m := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change p^(i+1) ≤ N at hn
  have hl : p ≤ p^(i+1) := Nat.le_self_pow (by omega) p
  have hu : i+1 < p^(i+1) := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le _)
  exact mem_image.mpr ⟨(p,i),mem_box.mpr ⟨hl.trans hn,hp,by omega⟩,rfl⟩

theorem outside (hn : n ∈ powers N m) (hout : n ∉ Icc 1 N) :
    N < n ∧ n ≤ N^m ∧ ¬n.Prime := by
  obtain ⟨⟨p,i⟩,hu,rfl⟩ := mem_image.mp hn
  obtain ⟨hle,hp,hk⟩ := mem_box.mp hu
  change p ≤ N at hle
  change p.Prime at hp
  change i < m at hk
  change p^(i+1) ∉ Icc 1 N at hout
  rw [mem_Icc] at hout
  have hs : 0 < p^(i+1) := pow_pos hp.pos _
  refine ⟨by change N < p^(i+1);omega,
    (Nat.pow_le_pow_left hle _).trans (Nat.pow_le_pow_right (hp.pos.trans_le hle) hk),?_⟩
  intro h
  have he := (Nat.Prime.pow_eq_iff h).mp (rfl : p^(i+1) = p^(i+1))
  change p = p^(i+1) ∧ i+1 = 1 at he
  omega

variable (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log (Nat.minFac n) else 0)
include ha

theorem nonneg (n : ℕ) : 0 ≤ a n := by
  rw [ha]
  split
  · rename_i hn
    exact (Real.log_pos (by exact_mod_cast (Nat.minFac_prime hn.ne_one).one_lt)).le
  · exact le_rfl

theorem nonneg_term {n : ℕ} (hn : 1 ≤ n) : 0 ≤ term a n :=
  div_nonneg (nonneg ha n) (mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn)))

theorem sum_eq (N m : ℕ) :
    ∑ n ∈ powers N m, term a n =
      ∑ p ∈ (range (N+1)).filter Nat.Prime, ∑ k ∈ range m, (1/(p:ℝ))^(k+1)/(k+1) := by
  rw [powers,sum_image (power_inj N m),box, sum_product]
  refine sum_congr rfl fun p hp ↦ sum_congr rfl fun k _ ↦ ?_
  have hp' := (mem_filter.mp hp).2
  have hpp : IsPrimePow (p^(k+1)) := (isPrimePow_nat_iff _).mpr ⟨p,k+1,hp',by omega,rfl⟩
  have hlog := Real.log_pos (by exact_mod_cast hp'.one_lt : (1:ℝ) < p)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
  simp only [term,power,ha,ite_eq_left hpp,hp'.pow_minFac (Nat.succ_ne_zero _),Nat.cast_pow,
    Real.log_pow,Nat.cast_add,Nat.cast_one]
  rw [div_pow,one_pow]
  field_simp

end DensityTail
end
end Erdos708.ProductClock
