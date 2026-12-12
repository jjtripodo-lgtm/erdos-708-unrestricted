module
public import Erdos708.SlimTransition
public import Erdos708.PairCost

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {L : ℝ → ℝ}

theorem log_one (D : LogRules L) : L 1 = 0 := by
  have := D.mul (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
  rw [one_mul] at this
  linarith

theorem log_power (D : LogRules L) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    L (x^n) = n * L x := by
  induction n with
  | zero => simp [log_one D]
  | succ n ih =>
    rw [pow_succ,D.mul (by positivity) hx,ih,Nat.cast_succ]
    ring

theorem double_log (D : LogRules L) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ y*y) : L x ≤ 2 * L y := by
  have hL := D.mono hx h
  rw [D.mul hy hy] at hL
  linarith

set_option maxHeartbeats 1200000 in
theorem init_calibration (D : LogRules L) : L (128402/100000) ≤ 1/4 := by
  have step0 : L (1000015258789/1000000000000) ≤ 1/65536 := by
    have h := D.tangent (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ)<1000015258789/1000000000000)
    rw [log_one D] at h
    linarith
  have step1 : L (1000030517810/1000000000000) ≤ 1/32768 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000030517810/1000000000000)
      (by norm_num : (0:ℝ)<1000015258789/1000000000000) (by norm_num)
    linarith only [h,step0]
  have step2 : L (1000061036551/1000000000000) ≤ 1/16384 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000061036551/1000000000000)
      (by norm_num : (0:ℝ)<1000030517810/1000000000000) (by norm_num)
    linarith only [h,step1]
  have step3 : L (1000122076827/1000000000000) ≤ 1/8192 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000122076827/1000000000000)
      (by norm_num : (0:ℝ)<1000061036551/1000000000000) (by norm_num)
    linarith only [h,step2]
  have step4 : L (1000244168556/1000000000000) ≤ 1/4096 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000244168556/1000000000000)
      (by norm_num : (0:ℝ)<1000122076827/1000000000000) (by norm_num)
    linarith only [h,step3]
  have step5 : L (1000488396730/1000000000000) ≤ 1/2048 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000488396730/1000000000000)
      (by norm_num : (0:ℝ)<1000244168556/1000000000000) (by norm_num)
    linarith only [h,step4]
  have step6 : L (1000977031991/1000000000000) ≤ 1/1024 := by
    have h := double_log D (by norm_num : (0:ℝ)<1000977031991/1000000000000)
      (by norm_num : (0:ℝ)<1000488396730/1000000000000) (by norm_num)
    linarith only [h,step5]
  have step7 : L (1001955018573/1000000000000) ≤ 1/512 := by
    have h := double_log D (by norm_num : (0:ℝ)<1001955018573/1000000000000)
      (by norm_num : (0:ℝ)<1000977031991/1000000000000) (by norm_num)
    linarith only [h,step6]
  have step8 : L (1003913859243/1000000000000) ≤ 1/256 := by
    have h := double_log D (by norm_num : (0:ℝ)<1003913859243/1000000000000)
      (by norm_num : (0:ℝ)<1001955018573/1000000000000) (by norm_num)
    linarith only [h,step7]
  have step9 : L (1007843036780/1000000000000) ≤ 1/128 := by
    have h := double_log D (by norm_num : (0:ℝ)<1007843036780/1000000000000)
      (by norm_num : (0:ℝ)<1003913859243/1000000000000) (by norm_num)
    linarith only [h,step8]
  have step10 : L (1015747586785/1000000000000) ≤ 1/64 := by
    have h := double_log D (by norm_num : (0:ℝ)<1015747586785/1000000000000)
      (by norm_num : (0:ℝ)<1007843036780/1000000000000) (by norm_num)
    linarith only [h,step9]
  have step11 : L (1031743160059/1000000000000) ≤ 1/32 := by
    have h := double_log D (by norm_num : (0:ℝ)<1031743160059/1000000000000)
      (by norm_num : (0:ℝ)<1015747586785/1000000000000) (by norm_num)
    linarith only [h,step10]
  have step12 : L (1064493948328/1000000000000) ≤ 1/16 := by
    have h := double_log D (by norm_num : (0:ℝ)<1064493948328/1000000000000)
      (by norm_num : (0:ℝ)<1031743160059/1000000000000) (by norm_num)
    linarith only [h,step11]
  have step13 : L (1133147366026/1000000000000) ≤ 1/8 := by
    have h := double_log D (by norm_num : (0:ℝ)<1133147366026/1000000000000)
      (by norm_num : (0:ℝ)<1064493948328/1000000000000) (by norm_num)
    linarith only [h,step12]
  have step14 : L (128402/100000) ≤ 1/4 := by
    have h := double_log D (by norm_num : (0:ℝ)<128402/100000)
      (by norm_num : (0:ℝ)<1133147366026/1000000000000) (by norm_num)
    linarith only [h,step13]
  exact step14

end
end Erdos708.Slim
