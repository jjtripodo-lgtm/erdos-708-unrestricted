module
public import Erdos708.RampClockBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

set_option warningAsError true
namespace Erdos708.ElementaryRamp
open Finset
noncomputable section

/-- The prime enumeration is strictly increasing, so its list
products and sums convert to finset products and sums without
multiplicities. -/
theorem enum_nodup {xs : List ℕ} {a : ℕ} (H : enumerationPage a xs = true) :
    xs.Nodup := by
  induction xs generalizing a with
  | nil => simp
  | cons p ps ih =>
    simp only [enumerationPage,Bool.and_eq_true,decide_eq_true_eq] at H
    have hp : p ≤ limit := by tauto
    have hs : enumerationPage p ps = true := by tauto
    refine List.nodup_cons.mpr ⟨?_,ih hs⟩
    intro hm
    exact (Nat.lt_irrefl _) ((enum_exact hs hp).mp hm).1

def under (p : ℕ) : Finset ℕ := (range p).filter Nat.Prime

theorem pre_primes {a b : List ℕ} {p : ℕ} (H : allPrimes = a ++ p::b) :
    a.Nodup ∧ a.toFinset = under p := by
  have h := (join all_checked linked).2.1
  change enumerationPage 1 allPrimes = true at h
  rw [H,enumeration_append,Bool.and_eq_true] at h
  have ha := h.1
  have hp := h.2
  simp only [enumerationPage,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hlt : endAt 1 a < p := by tauto
  have hg : noPrime (endAt 1 a+1) p = true := by tauto
  have hlim : p ≤ limit := by tauto
  refine ⟨enum_nodup ha,?_⟩
  ext q
  simp only [List.mem_toFinset,under,mem_filter,mem_range,enum_exact ha (by decide)]
  constructor
  · rintro ⟨_,hle,hpr⟩
    exact ⟨hle.trans_lt hlt,hpr⟩
  · rintro ⟨hlt',hpr⟩
    have hle : q ≤ endAt 1 a := by
      by_contra! hgt
      exact noPrime_sound hg (by omega) hlt' (by omega) hpr
    exact ⟨hpr.one_lt,hle,hpr⟩

theorem realV_pre {a b : List ℕ} {p : ℕ} (H : allPrimes = a ++ p::b) :
    realV a = ∏ q ∈ under p, (1-1/(q:ℝ)) := by
  obtain ⟨h1,h2⟩ := pre_primes H
  rw [realV,← List.prod_toFinset _ h1,h2]
  apply Finset.prod_congr rfl
  intro q hq
  have hp := (mem_filter.mp hq).2
  have ha : 1 ≤ q := hp.one_le
  unfold vFactor
  rw [Nat.cast_sub ha, Nat.cast_one, sub_div]
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [div_self hq0]

theorem realK_pre {a b : List ℕ} {p : ℕ} (H : allPrimes = a ++ p::b) :
    realK a = ∑ q ∈ under p, kFactor q := by
  obtain ⟨h1,h2⟩ := pre_primes H
  rw [realK,← List.sum_toFinset _ h1,h2]

end
end Erdos708.ElementaryRamp
