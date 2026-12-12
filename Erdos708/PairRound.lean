module
public import Erdos708.SlimValue
public import Erdos708.PairCubic

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Finset Erdos708.Double.Problem Erdos708.ProductClock
open scoped Classical
noncomputable section

variable {N p j z t : ℕ} {B : ℝ} {L : ℝ → ℝ}


theorem sum_round (hj : 0 < j) (r : ℕ) :
    2*(1+12/(j:ℝ))*val r ≤ val (up (2*(j+12)*r) j) := by
  apply le_trans _ (val_up _ hj)
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj
  have hS := S_pos
  unfold val
  push_cast
  exact le_of_eq (by field_simp)

theorem cubic_round (hj : 0 < j) (hz : 0 < z) (ht : t ≤ z) :
    2*(1+12/(j:ℝ))*(poly ((t:ℝ)/z)+(3/2)/((z:ℝ)/(8*S))^2) ≤
      val (up ((j+12)*(6*t*z*z-3*t*t*z+2*t^3+9*64*S*S*z)*S) (3*j*z^3)) := by
  apply le_trans _ (val_up _ (by positivity : 0 < 3*j*z^3))
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast hz
  have hS := S_pos
  have hs : 3*t*t*z ≤ 6*t*z*z := by gcongr; omega
  unfold val poly
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add, Nat.cast_add, Nat.cast_sub hs]
  push_cast
  exact le_of_eq (by field_simp; ring)

theorem factor_round {w : ℝ} (hj : 0 < j) (h : (j:ℝ) ≤ 4*w) :
    2*(1+3/w) ≤ 2*(1+12/(j:ℝ)) := by
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj
  have hw : 0 < w := by linarith
  have : 3/w ≤ 12/(j:ℝ) := (div_le_div_iff₀ hw hj0).mpr (by linarith)
  linarith

theorem exp_round {x w : ℝ} (hj : 4*w < (j:ℝ)+1) (hs : z ≤ (j+1)*S)
    (hs' : (j+1)*S-z = t) (hz : 0 < z) (hx : (z:ℝ)/(8*S) ≤ x) (hw : 0 < w) :
    w/(2*x)-1 ≤ (t:ℝ)/z := by
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast hz
  have hS := S_pos
  have hx0 := lt_of_lt_of_le (by positivity) hx
  have h1 : (t:ℝ) = ((j:ℝ)+1)*S-z := by
    rw [← hs',Nat.cast_sub hs]
    push_cast
    rfl
  rw [h1]
  have h2 : w/(2*x) ≤ w/(2*((z:ℝ)/(8*S))) :=
    div_le_div_of_nonneg_left hw.le (by positivity) (by gcongr)
  refine (sub_le_sub h2 (le_refl (1:ℝ))).trans ?_
  field_simp
  linarith [mul_lt_mul_of_pos_right hj hS]


end
end Erdos708.Slim

