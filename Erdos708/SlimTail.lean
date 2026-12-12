module
public import Erdos708.SlimValue

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section

theorem val_max (x y : ℕ) : max (val x) (val y) = val (max x y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (val_mono h)]
  · rw [max_eq_left h,max_eq_left (val_mono h)]

theorem val_jump (p : ℕ) : 4 * val (hiLog p) ≤ jump p := by
  have hu := up_ge (4 * hiLog p) (show 0 < S from by decide)
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] at hu
  exact hu

theorem tail_ratio {b p y : ℕ} (hp : 0 < p) (hb : b < 48*S) {z : ℝ}
    (hz : z ≤ val b) :
    ((192:ℝ)/(192-4*z))^8 * val y / p ≤
      val (up ((48*S)^8 * y) (p*(48*S-b)^8)) := by
  have hS := S_pos
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hsub : (b:ℝ) < 48*S := by exact_mod_cast hb
  have h1 : val b < 48 := (div_lt_iff₀ hS).mpr hsub
  have h2 : (192:ℝ)/(192-4*z) ≤ (48*(S:ℝ))/(48*S-b) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    have hv := (le_div_iff₀ hS).mp hz
    linarith
  refine le_trans ?_ (val_up _ (Nat.mul_pos hp (pow_pos (Nat.sub_pos_of_lt hb) 8)))
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (div_nonneg (by norm_num) (by linarith)) h2 8) (val_nonneg y)) hp'.le)
  unfold val
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_sub hb.le,Nat.cast_mul,Nat.cast_ofNat,div_pow]
  apply le_of_eq
  have hx : 0 < 48*(S:ℝ)-b := by linarith
  field_simp

end
end Erdos708.Slim
