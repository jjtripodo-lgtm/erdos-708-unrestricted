module
public import Erdos708.MertensCycle

@[expose] public section


set_option warningAsError true
namespace Erdos708.Mertens
open Buchstab
noncomputable section

theorem decay {u : ℕ} (hu : 2 ≤ u) : ((u:ℝ)+2)*(1/2:ℝ)^u ≤ 1 := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    push_cast
    rw [pow_succ (1/2:ℝ)]
    have h : 0 ≤ ((n:ℝ)+1)*(1/2:ℝ)^n := by positivity
    linarith

/-- A finite error estimate at the two rough harmonic cutoffs. -/
theorem at_grid {D : ℕ → ℝ} {m u : ℕ} (hd : Renewal D m)
    (hm : 18 ≤ m) (hu : 2 ≤ u) (hu' : 25*u^2 ≤ m)
    {w : ℝ → ℝ} (hw : Equation w) {κ : ℝ} (hc : EulerValue κ)
    (hk : 0 ≤ κ) (hk' : κ ≤ 1) : |D (m*u) - κ*u| ≤ 7 := by
  have hm' : (18:ℝ) ≤ m := by exact_mod_cast hm
  have hu0 : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hu1 : (25:ℝ)*(u:ℝ)^2 ≤ m := by exact_mod_cast hu'
  have hp : (0:ℝ) < m := by linarith
  let t := grid m (m*u+1)
  have ht : t = (u:ℝ)+1+1/m := by
    unfold t grid
    push_cast
    field_simp
    ring
  have hu2 : (u:ℝ) ≤ t := by linarith [show (0:ℝ) ≤ 1/(m:ℝ) by positivity]
  have hu3 : t ≤ (u:ℝ)+2 := by linarith [(div_le_one hp).mpr (show (1:ℝ) ≤ m by linarith)]
  have hu4 : t ≤ m := by nlinarith [sq_nonneg ((u:ℝ)-2)]
  have h1 : |D (m*u) - cumulative m (m*u)| ≤ 3 := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (m:ℝ)^3)
    apply (comparison hd hm hw (m*u)).trans
    push_cast
    linarith [mul_le_mul_of_nonneg_left hu1 (sq_nonneg (m:ℝ)),
      show (0:ℝ) ≤ (m:ℝ)^3 by positivity]
  have h2 : |cumulative m (m*u) - t*w t| ≤ 1 :=
    (cumulative_mesh (by omega : 0 < m) (m*u) hw).trans ((div_le_one hp).mpr hu4)
  have h3 : |t*w t - t*κ| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < t)]
    apply le_trans _ (decay hu)
    exact mul_le_mul hu3 (hw.euler_ray hc (by omega : 1 ≤ u) hu2) (abs_nonneg _) (by positivity)
  have h4 : |t*κ - κ*u| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right hu2 hk, mul_le_mul_of_nonneg_right hu3 hk]
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

theorem normalize_numeric {κ h X V D F : ℝ} (hh : 4 ≤ h)
    (hk : κ ≤ 1) (hV : V ≤ 1)
    (hd : |D-κ*h^2| ≤ 7) (hf : |F-κ*(h^2+h)| ≤ 7)
    (hl : V*(h^2*X) ≤ D) (hu : D ≤ V*(1+(h^2+h)*X)+3*F/h) :
    |V*X-κ| ≤ 12/h := by
  have hp : 0 < h := by linarith
  have h2 : 16 ≤ h^2 := by nlinarith
  rw [abs_le] at hd hf
  have hv : V*X ≤ 2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg h)]
  have hF : 3*F/h ≤ 3*h+9 := by
    rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ h^2+h)]
  rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hp <;> linarith [mul_le_mul_of_nonneg_right hv hp.le]

end
end Erdos708.Mertens
