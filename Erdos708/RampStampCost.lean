module
public import Erdos708.RampEnumeration
public import Erdos708.MangoldtBounded

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 900000
namespace Erdos708.ElementaryRamp
open Finset FloorKernels ArithmeticFunction
noncomputable section

def StampLogs : Prop := ∀ p : ℕ, 1 ≤ p → p ≤ limit →
  (logLo p:ℝ) ≤ scale * Real.log p ∧ scale * Real.log p ≤ logHi p

theorem stamp_low {a b : ℕ} (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by positivity : (0:ℝ) < b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem stamp_high {a b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ ceilD a b := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < b)).mpr
  suffices h : a ≤ ceilD a b * b by exact_mod_cast h
  unfold ceilD
  have h := Nat.mod_add_div (a+b-1) b
  have ht := Nat.mod_lt (a+b-1) hb
  rw [Nat.mul_comm]
  omega

theorem stamp_sub {a b : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : (a:ℝ)-b ≤ x) : ((a-b:ℕ):ℝ) ≤ x := by
  rcases le_total b a with h' | h'
  · rwa [Nat.cast_sub h']
  rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero]
  exact hx

theorem stamp_sub' {a b : ℕ} {x : ℝ}
    (h : x ≤ (a:ℝ)-b) : x ≤ ((a-b:ℕ):ℝ) := by
  have h' : a ≤ a-b+b := by omega
  have hc : (a:ℝ) ≤ ((a-b:ℕ):ℝ)+b := by exact_mod_cast h'
  linarith

def massR (p q : ℕ) : ℝ := scale * (Real.log p / q)
def massD (p q : ℕ) : ℝ := massR p q * (Real.log limit - Real.log q)

theorem stamp_r (h : StampLogs) {p q : ℕ} (hp : 1 ≤ p) (hpl : p ≤ limit)
    (hq : 0 < q) :
    ((logLo p/q:ℕ):ℝ) ≤ massR p q ∧ massR p q ≤ ceilD (logHi p) q := by
  unfold massR
  rw [←mul_div_assoc]
  exact ⟨(stamp_low hq).trans (div_le_div_of_nonneg_right (h p hp hpl).1 (by positivity)),
    (div_le_div_of_nonneg_right (h p hp hpl).2 (by positivity)).trans (stamp_high hq)⟩


end
end Erdos708.ElementaryRamp

