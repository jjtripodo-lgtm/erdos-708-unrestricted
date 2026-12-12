module
public import Erdos708.BuchstabLimit
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp

@[expose] public section


set_option warningAsError true
namespace Erdos708.Buchstab
open Finset

private theorem coeff_eq (m j : ℕ) :
    coeff m j = (-1/(m:ℝ))^j / (j.factorial:ℝ) := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    rw [coeff,ih,pow_succ,Nat.factorial_succ]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem exponential_calibrated : Calibrated (fun m => Real.exp (-1/(m:ℝ))) := by
  intro m hm ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  refine ⟨N,fun n hn => ?_⟩
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hx : |(-1:ℝ)/m| ≤ 1 := by
    rw [abs_div,abs_neg,abs_one,abs_of_pos (by linarith : (0:ℝ) < m)]
    exact one_div_le_one_div_of_le zero_lt_one hm' |>.trans (by norm_num)
  have hh : 2/ε < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hn' : 0 < (n:ℝ) := (by positivity : (0:ℝ) < 2/ε).trans hh
  have hnf : (n:ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
  have hn1 : 1 ≤ (n:ℝ) := by
    have h : 0 < n := by exact_mod_cast hn'
    exact_mod_cast h
  simp only [coeff_eq]
  rw [abs_sub_comm]
  apply (Real.exp_bound hx (by exact_mod_cast hn' : 0 < n)).trans
  apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hx))
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (n.factorial:ℝ)*n)).mpr
  push_cast
  have ha : 2 ≤ ε*(n.factorial:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp (hh.trans_le hnf)).le
  linarith only [mul_le_mul_of_nonneg_right ha hn'.le,hn1]

end Erdos708.Buchstab
