module
public import Erdos708.ClockEnvelope
public import Erdos708.SlimChecks

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section

/-- Real interpretation of the integer certificate unit. -/
def val (n : ℕ) : ℝ := (n:ℝ)/S

theorem S_pos : 0 < (S:ℝ) := by norm_num [S]

theorem val_mono {x y : ℕ} (h : x ≤ y) : val x ≤ val y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) S_pos.le

theorem val_nonneg (x : ℕ) : 0 ≤ val x :=
  div_nonneg (Nat.cast_nonneg _) S_pos.le

theorem val_add (x y : ℕ) : val (x+y) = val x + val y := by
  simp only [val,Nat.cast_add,add_div]

theorem val_mul (x y : ℕ) : val (x*y) = val x * y := by
  simp only [val,Nat.cast_mul,div_mul_eq_mul_div]

theorem up_ge {b : ℕ} (a : ℕ) (hb : 0 < b) :
    (a:ℝ)/b ≤ up a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  have h : a ≤ up a b * b := by
    unfold up
    have hh := Nat.mod_lt (a+b-1) hb
    have he := Nat.mod_add_div (a+b-1) b
    rw [Nat.mul_comm _ b]
    omega
  exact_mod_cast h

theorem val_up {b : ℕ} (a : ℕ) (hb : 0 < b) : val a / b ≤ val (up a b) := by
  unfold val
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right (up_ge a hb) S_pos.le

theorem val_floor {b : ℕ} (a : ℕ) (hb : 0 < b) : val (a / b) ≤ val a / b := by
  unfold val
  rw [div_right_comm]
  apply div_le_div_of_nonneg_right _ S_pos.le
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem val_ratio {p : ℕ} (hp : 0 < p) (x : ℕ) :
    val (x*(p-1))/p = val x - val x / p := by
  rw [val_mul,Nat.cast_sub hp,Nat.cast_one]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  field_simp

structure Interpreted (L : ℝ → ℝ) (x : Grid) : Prop where
  lo : val x.lo ≤ density x.p
  hi : density x.p ≤ val x.hi
  env : Envelope L 4 192 x.p (fun j ↦ val (x.F j)) (fun j ↦ val (x.U j))
    (val x.F8) (val x.U8)

/-- Only the integer step equations needed for directed propagation. -/
structure Transition (x y : Grid) : Prop where
  grow : x.p < y.p
  lower : y.lo = x.lo*(y.p-1)/y.p
  upper : y.hi = up (x.hi*(y.p-1)) y.p
  tail : tailStep x y = true
  cells : ∀ j ≤ 192, updateCell x y j = true


end
end Erdos708.Slim
