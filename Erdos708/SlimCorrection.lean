module
public import Erdos708.SlimSeries

@[expose] public section


set_option warningAsError true
set_option maxHeartbeats 1600000
namespace Erdos708.Slim

private theorem correction_aux {z w : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/3)
    (hl : 2*z ≤ w) (hh : w ≤ 2*z+2*z^3/3+2*z^5/(1-z^2)) :
    z^3/(1-z^2)^2 ≤ 2*z/(1-z^2)-w ∧
    2*z/(1-z^2)-w ≤ 2*z^3/(1-z^2)^2 := by
  have h₂ := pow_le_pow_left₀ hz hu 2
  have h₃ : 8/9 ≤ 1-z^2 := by linarith only [h₂]
  have hd : 0 < 1-z^2 := by linarith only [h₃]
  have hn := pow_nonneg hz 3
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/9) h₃ 2
  constructor
  · calc
      _ ≤ 4*z^3/3 := by
        apply (div_le_iff₀ (pow_pos hd 2)).mpr
        linarith only [hn,mul_le_mul_of_nonneg_left hc hn]
      _ = 2*z/(1-z^2) - (2*z+2*z^3/3+2*z^5/(1-z^2)) := by field_simp; ring
      _ ≤ _ := sub_le_sub_left hh _
  · calc
      _ ≤ 2*z/(1-z^2)-2*z := sub_le_sub_left hl _
      _ = 2*z^3/(1-z^2) := by field_simp; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by linarith only [hn]) (pow_pos hd 2)
        rw [pow_two]
        exact mul_le_of_le_one_right hd.le (sub_le_self _ (sq_nonneg _))

theorem correction_step {x w : ℝ} (hx : 1 ≤ x)
    (hl : 2*(1/(2*x+1)) ≤ w)
    (hh : w ≤ 2*(1/(2*x+1))+2*(1/(2*x+1))^3/3+
      2*(1/(2*x+1))^5/(1-(1/(2*x+1))^2)) :
    1/(16*x^2)-1/(16*(x+1)^2) ≤ 1/(x+1)+1/(2*x)-1/(2*(x+1))-w ∧
    1/(x+1)+1/(2*x)-1/(2*(x+1))-w ≤ 1/(8*x^2)-1/(8*(x+1)^2) := by
  have hx' : 0 < x := by linarith only [hx]
  have hd : 0 < 2*x+1 := by linarith only [hx]
  have hz : (0:ℝ) ≤ 1/(2*x+1) := by positivity
  have hu : (1:ℝ)/(2*x+1) ≤ 1/3 := (div_le_iff₀ hd).mpr (by linarith only [hx])
  have h := correction_aux hz hu hl hh
  have he : 1-(1/(2*x+1))^2 = 4*x*(x+1)/(2*x+1)^2 := by field_simp; ring
  rw [he] at h
  have h₁ : 1/(x+1)+1/(2*x)-1/(2*(x+1)) = 2*(1/(2*x+1))/(4*x*(x+1)/(2*x+1)^2) :=
    by field_simp; ring
  have h₂ : 1/(16*x^2)-1/(16*(x+1)^2) = (1/(2*x+1))^3/(4*x*(x+1)/(2*x+1)^2)^2 :=
    by field_simp; ring
  have h₃ : 1/(8*x^2)-1/(8*(x+1)^2) = 2*(1/(2*x+1))^3/(4*x*(x+1)/(2*x+1)^2)^2 :=
    by field_simp; ring
  rw [h₁,h₂,h₃]
  exact h

end Erdos708.Slim
