module
public import Erdos708.MertensTent
public import Erdos708.MertensGrid

@[expose] public section

set_option warningAsError true
namespace Erdos708.Mertens
open Finset FloorKernels
noncomputable section

def harm (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, (i:ℝ)⁻¹

theorem harm_step (n : ℕ) : harm (n+1) = harm n + ((n:ℝ)+1)⁻¹ := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  unfold harm
  rw [he, sum_insert (by simp),Nat.cast_add,Nat.cast_one,add_comm]

theorem log_step {x : ℝ} (hx : 0 < x) :
    (x+1)⁻¹ ≤ Real.log (x+1) - Real.log x ∧ Real.log (x+1)-Real.log x ≤ x⁻¹ := by
  have hp : 0 < x+1 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hp)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hx.ne' hp.ne'] at h1
  rw [Real.log_div hp.ne' hx.ne'] at h2
  constructor
  · have hh : x/(x+1)-1 = -(x+1)⁻¹ := by field_simp; ring
    linarith
  · have hh : (x+1)/x-1 = x⁻¹ := by field_simp; ring
    linarith

theorem harmonic_lower (n : ℕ) : Real.log ((n:ℝ)+1) ≤ harm n := by
  induction n with
  | zero => simp [harm]
  | succ n ih =>
    rw [Nat.cast_succ, harm_step]
    linarith [(log_step (by positivity : (0:ℝ) < (n:ℝ)+1)).2]

theorem harmonic_upper {n : ℕ} (hn : 1 ≤ n) : harm n ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [harm]
  | succ n hn ih =>
    rw [Nat.cast_succ, harm_step]
    linarith [(log_step (by exact_mod_cast hn : (0:ℝ) < n)).1]

theorem harmonic {z : ℝ} (hz : 1 ≤ z) :
    Real.log z ≤ H ∅ z ∧ H ∅ z ≤ 1 + Real.log z := by
  have hp := zero_lt_one.trans_le hz
  have hm : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa)
  have h1 := harmonic_lower ⌊z⌋₊
  have h2 := harmonic_upper hm
  rw [H,cells_empty]
  constructor
  · exact (Real.log_le_log hp (Nat.lt_floor_add_one z).le).trans h1
  · have h3 := Real.log_le_log (by exact_mod_cast hm : (0:ℝ) < ⌊z⌋₊) (Nat.floor_le hp.le)
    exact h2.trans (by linarith)

theorem from_harmonic {P : Finset ℕ} (hp : IsList P) {κ h X x z : ℝ} (hh : 4 ≤ h)
    (hX : 0 < X) (hx : 1 ≤ x) (hxz : x ≤ z)
    (hlx : Real.log x = h^2*X) (hlz : Real.log z = (h^2+h)*X)
    (hk : κ ≤ 1) (hc : charge P ≤ 3*X)
    (hd : |H P x-κ*h^2| ≤ 7) (hf : |H P z-κ*(h^2+h)| ≤ 7) :
    |density P * X - κ| ≤ 12/h := by
  have hpos : 0 < h := by linarith
  have dh := density_range hp
  apply normalize_numeric hh hk dh.2 hd hf
  · rw [← hlx]
    exact (mul_le_mul_of_nonneg_left (harmonic hx).1 dh.1).trans (H_floor hp (by linarith))
  have hs := transfer hp (by linarith : 0 < x) hxz (by positivity : 0 ≤ h*X)
    (by linarith)
  have hu := (harmonic (hx.trans hxz)).2
  rw [hlz] at hu
  have hz : 0 ≤ H P z := sum_nonneg (fun _ _ => by positivity)
  have hl := mul_le_mul_of_nonneg_left hu (mul_nonneg dh.1 (mul_pos hpos hX).le)
  have hm := mul_le_mul_of_nonneg_right hc hz
  apply le_of_mul_le_mul_left _ (mul_pos hpos hX)
  rw [mul_add, mul_assoc h X (3*H P z/h)]
  have he : h*(X*(3*H P z/h)) = 3*X*H P z := by field_simp
  linarith

end
end Erdos708.Mertens
