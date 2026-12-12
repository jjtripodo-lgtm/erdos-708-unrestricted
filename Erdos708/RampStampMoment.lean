module
public import Erdos708.RampStampCost

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 900000
namespace Erdos708.ElementaryRamp
open Finset FloorKernels ArithmeticFunction
noncomputable section

theorem stamp_d (h : StampLogs) {p a : ℕ} (hp : 1 ≤ p) (hpl : p ≤ limit)
    (hq : p^a ≤ limit) :
    ((logLo p*(logLo limit - a*logHi p)/(p^a*scale):ℕ):ℝ) ≤ massD p (p^a) ∧
    massD p (p^a) ≤ ceilD (logHi p*(logHi limit - a*logLo p)) (p^a*scale) := by
  have hs : 0 < scale := by decide
  have hprod : 0 < p^a*scale := Nat.mul_pos (pow_pos hp _) hs
  have ht : 0 < (↑(p^a*scale):ℝ) := by exact_mod_cast hprod
  have hl : 0 ≤ Real.log limit - Real.log ↑(p^a) :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hq))
  have hv := h limit (by decide) le_rfl
  have hc := h p hp hpl
  have hlo : ((logLo limit-a*logHi p:ℕ):ℝ) ≤
      scale * (Real.log limit - Real.log ↑(p^a)) := by
    apply stamp_sub (mul_nonneg (by positivity) hl)
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_pow]
    linarith only [hv.1,mul_le_mul_of_nonneg_left hc.2 (Nat.cast_nonneg (α:=ℝ) a)]
  have hhi : scale * (Real.log limit - Real.log ↑(p^a)) ≤
      ((logHi limit-a*logLo p:ℕ):ℝ) := by
    apply stamp_sub'
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_pow]
    linarith only [hv.2,mul_le_mul_of_nonneg_left hc.1 (Nat.cast_nonneg (α:=ℝ) a)]
  have he : massD p (p^a) = scale * Real.log p *
      (scale * (Real.log limit - Real.log ↑(p^a))) / ↑(p^a*scale) := by
    unfold massD massR
    rw [Nat.cast_mul]
    field_simp
  rw [he]
  constructor
  · apply (stamp_low hprod).trans
    apply div_le_div_of_nonneg_right _ ht.le
    rw [Nat.cast_mul]
    exact mul_le_mul hc.1 hlo (by positivity) ((Nat.cast_nonneg _).trans hc.1)
  apply le_trans _ (stamp_high hprod)
  apply div_le_div_of_nonneg_right _ ht.le
  rw [Nat.cast_mul]
  exact mul_le_mul hc.2 hhi (mul_nonneg (by positivity) hl) (Nat.cast_nonneg _)


end
end Erdos708.ElementaryRamp

