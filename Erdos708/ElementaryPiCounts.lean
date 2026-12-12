module
public import Erdos708.VSmallCounts
public import Erdos708.ElementaryPiBounds

@[expose] public section

set_option warningAsError true
namespace Erdos708.ElementaryPi
open Erdos708.ProductClock Erdos708.ProductClock.Recip Erdos708.Double.Problem

theorem pc_eq (n : ℕ) : pc n = (n.primeCounting:ℝ) := by
  unfold pc below Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range,Nat.floor_natCast]
  
theorem LogFacts.smallCounts {L : ℝ → ℝ} (H : LogFacts L) : SmallCounts L := by
  constructor
  · intro n h h'
    have ht := pi_upper H h (by omega)
    rw [ite_eq_left h', ←mul_div_assoc] at ht
    rw [pc_eq]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp ht
  · intro n h h'
    have ht := pi_upper H (by omega) h'
    rw [ite_eq_right (not_lt.mpr h), ←mul_div_assoc] at ht
    rw [pc_eq]
    exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp ht
  · rw [pc_eq]
    norm_num only [Nat.cast_ofNat]
    linarith only [pi_at_30000 H]
  · intro n h h'
    have hr := H.ratio n (n+1) (by omega) (by omega)
    push_cast at hr
    have ht := (pi_lower H h h').trans (mul_le_mul_of_nonneg_left hr (by positivity))
    rw [←mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n:ℝ)),one_mul] at ht
    rw [pc_eq]
    exact ht

end Erdos708.ElementaryPi
