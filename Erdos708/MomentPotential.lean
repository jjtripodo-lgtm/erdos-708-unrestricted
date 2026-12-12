module
public import Erdos708.FloorReal

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.PrimeTail
open Finset
noncomputable section

def potential (r : ℝ) := (Real.log r+2)/(2*r)

theorem drop {q : ℝ} (hq : 4 ≤ q) :
    Real.log q * (q/(q-1)/q^2) ≤ potential (q-2) - potential q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hq2 : 0 < q-2 := by linarith
  have hl := Real.log_nonneg (show 1 ≤ q by linarith)
  have hr := Real.log_le_sub_one_of_pos (div_pos hq0 hq2)
  rw [Real.log_div hq0.ne' hq2.ne'] at hr
  have h1 : (Real.log q - Real.log (q-2))*(q-2) ≤ 2 := by
    have h2 := mul_le_mul_of_nonneg_right hr hq2.le
    rw [sub_mul (q/(q-2)),div_mul_cancel₀ _ hq2.ne'] at h2
    linarith
  calc
    _ = Real.log q / (q*(q-1)) := by field_simp
    _ ≤ Real.log q / (q*(q-2)) :=
      div_le_div_of_nonneg_left hl (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) hq0.le)
    _ ≤ _ := by
      unfold potential
      field_simp
      have h3 : (Real.log q - Real.log (q-2))*q ≤ 4 := by
        apply (le_div_iff₀ hq0).mp
        exact ((le_div_iff₀ hq2).mpr h1).trans
          ((div_le_div_iff₀ hq2 hq0).mpr (by linarith))
      linarith only [h3]

def tail (j : ℕ) := -potential (2*j-1)

theorem cap500 : Real.log 500 ≤ 65/10 := by
  have h := Erdos708.FloorKernels.cap_real
  rw [show (250000:ℝ) = 500*500 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at h
  linarith

theorem sum_drop {m : ℕ} (hm : 250 ≤ m) :
    ∑ j ∈ Ico 250 m, (tail (j+1)-tail j) ≤ 85/9980 := by
  rw [sum_Ico_sub _ hm]
  have hm' : 250 ≤ (m:ℝ) := by exact_mod_cast hm
  have hh : tail m ≤ 0 := by
    have hl := Real.log_nonneg (show 1 ≤ 2*(m:ℝ)-1 by linarith)
    exact neg_nonpos.mpr (div_nonneg (by linarith) (by linarith))
  have h2 : -(85/9980) ≤ tail 250 := by
    unfold tail potential
    norm_num
    linarith only [cap500,Real.log_le_log (by norm_num : (0:ℝ) < 499) (by norm_num : (499:ℝ) ≤ 500)]
  linarith

end
end Erdos708.ProductClock.PrimeTail
