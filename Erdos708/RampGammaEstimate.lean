module
public import Erdos708.SlimRealLog

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 900000
namespace Erdos708.ElementaryRamp
open Slim Real

theorem gamma_estimate {g : ℝ}
    (hk : (kl:ℝ) ≤ S*Real.exp (-g) ∧ S*Real.exp (-g) ≤ kh) :
    0.57721558 ≤ g ∧ g ≤ 0.57721659 := by
  have hl := (lowLog_bounds actual_series (x:=S) (y:=kh) (by decide) (by decide) (by decide)).1
  have hu := (lowLog_bounds actual_series (x:=S) (y:=kl) (by decide) (by decide) (by decide)).2
  have h1 : lowLog S kh = 5772155815581690 := by decide +kernel
  have h2 : lowLog S kl = 5772165815682694 := by decide +kernel
  rw [h1] at hl
  rw [h2] at hu
  have hs : 0 < (S:ℝ) := by norm_num [S]
  have hL := Real.log_le_log (mul_pos hs (Real.exp_pos _)) hk.2
  have hU := Real.log_le_log (show (0:ℝ) < kl by norm_num [kl]) hk.1
  rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp] at hL hU
  have hl' := hl.trans (mul_le_mul_of_nonneg_left (show log S-log kh ≤ g by linarith) hs.le)
  have hu' := (mul_le_mul_of_nonneg_left (show g ≤ log S-log kl by linarith) hs.le).trans hu
  norm_num [S] at hl' hu'
  constructor <;> linarith only [hl',hu']

end Erdos708.ElementaryRamp
