module
public import Erdos708.SlimBracket

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section

variable {a w T d : ℝ} {e : ℕ} {q r : ℝ → ℝ}

private theorem tail_arithmetic {l k u : ℕ}
    (hk : 0 < (k:ℝ)) (hu : 0 < (u:ℝ))
    (h : e*kh^3*(u*(241*k+40*u))^8 < c*l^3*(16*k^2)^8) :
    val e ≤ ((l:ℝ)/kh)^3 * val c * (16*(k:ℝ)^2 / (u*(241*(k:ℝ)+40*u)))^8 := by
  have h' : (e:ℝ)*kh^3*(u*(241*(k:ℝ)+40*u))^8 < c*(l:ℝ)^3*(16*(k:ℝ)^2)^8 := by
    exact_mod_cast h
  have hh := kh_pos
  have hS := S_pos
  unfold val
  rw [div_pow,div_pow]
  field_simp
  rw [mul_pow _ (241*(k:ℝ)+40*u),mul_pow (16:ℝ), ←pow_mul] at h'
  ring_nf at h' ⊢
  exact h'.le

private theorem time_scale {k u : ℝ} (ha : 0 < a) (hk : 0 < k) (hu : 0 < u)
    (hw : 48 ≤ w) (hh : a ≤ u/k) :
    16*k^2 / (u*(241*k+40*u)) ≤ 16/5 / time (w+1/5) a * (4*w/192) := by
  have hw0 : 0 < w := by linarith
  have h₁ := mul_le_mul hh
    (show w+1/5+8*a ≤ w+1/5+8*(u/k) by linarith) (by positivity) (by positivity)
  have h₂ : w+1/5+8*(u/k) ≤ (w/48)*(48+1/5+8*(u/k)) := by
    nlinarith only [hw,mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ u/k by positivity)]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  let v := time (w+1/5) a
  have hv : 0 < v := by unfold v time; positivity
  change _ ≤ 16/5 / v * (4*w/192)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hv).mpr
  apply le_trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  apply le_of_eq
  field_simp
  ring

theorem boundary_tail (H : Bracket a) (D : Compact.Profiles q r correction T)
    (hw : 48 ≤ w) (ht : T ≤ time (w+1/5) a)
    (hc : bndTail e = true) (hd : d*(4*w/192)^8 ≤ val e) :
    d ≤ charge q correction (w+1/5) a := by
  have ha : 0 < a := by linarith only [H.low]
  have hk := kl_pos
  have hu : 0 < ((table 108).hi:ℝ) :=
    lt_of_lt_of_le (mul_pos ha hk) ((le_div_iff₀ hk).mp H.hi)
  have htime : 16/5 ≤ time (w+1/5) a := by
    unfold time
    nlinarith [H.low]
  have hw0 : 0 < w := by linarith
  simp only [bndTail,decide_eq_true_eq] at hc
  have h₁ := tail_arithmetic (l := (table 108).lo) (e := e) hk hu hc
  have h₂ := time_scale ha hk hu hw H.hi
  have h₃ := mul_le_mul (pow_le_pow_left₀ (by positivity) H.lo 3)
    (show val c ≤ 85/1000 by norm_num [val,c,S]) (val_nonneg _) (by positivity)
  have hv : 0 < time (w+1/5) a := by linarith only [htime]
  have h₄ := (hd.trans h₁).trans (mul_le_mul h₃
    (pow_le_pow_left₀ (by positivity) h₂ 8) (by positivity) (by positivity))
  unfold charge
  apply le_add_of_nonneg_of_le (mul_nonneg ha.le (D.g_nonneg _ ht))
  rw [correction_above htime]
  rw [mul_pow (16/5 / time (w+1/5) a), ←mul_assoc (a^3 * _)] at h₄
  rw [←mul_assoc]
  exact (mul_le_mul_iff_left₀ (by positivity : 0 < (4*w/192)^8)).mp h₄

end
end Erdos708.Slim
