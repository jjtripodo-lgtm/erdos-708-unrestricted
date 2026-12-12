module
public import Erdos708.SlimRealLog
public import Erdos708.SlimEuler
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section


set_option warningAsError true
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Erdos708.Slim
open Real

private theorem real_harmonic_step (n : ℕ) :
    (harmonic (n+1):ℝ) = (harmonic n:ℝ)+1/(n+1:ℝ) := by
  rw [harmonic_succ]
  push_cast
  rw [one_div]

private theorem real_euler_coarse (n : ℕ) (hn : 1000 ≤ n) :
    eulerMascheroniConstant ≤ (harmonic n:ℝ)-log n ∧
      (harmonic n:ℝ)-log n ≤ eulerMascheroniConstant+1/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
  rw [eulerMascheroniSeq', ite_eq_right (by omega)] at hl
  refine ⟨hl,?_⟩
  have hu := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  unfold eulerMascheroniSeq at hu
  have ht := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < ((n:ℝ)+1)/n)
  rw [Real.log_div (by positivity) hn'.ne',add_div,div_self hn'.ne'] at ht
  linarith only [hu,ht]

theorem actual_kappa :
    (kl:ℝ) ≤ S*Real.exp (-Real.eulerMascheroniConstant) ∧
    S*Real.exp (-Real.eulerMascheroniConstant) ≤ kh :=
  kappa_of_correction actual_series Real.strictMonoOn_log (Real.exp_pos _)
    (Real.log_exp _) (H := fun n => (harmonic n:ℝ)) (by simp)
    real_harmonic_step (euler_bracket (H := fun n => (harmonic n:ℝ)) (L := Real.log) (γ := Real.eulerMascheroniConstant) real_harmonic_step real_euler_coarse actual_local)


theorem actual_gamma :
    57/100 ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ 58/100 := by
  have cert : (0 < kl ∧ kl ≤ S ∧ S ≤ 2*kl) ∧ (0 < kh ∧ kh ≤ S ∧ S ≤ 2*kh) ∧
      57*S ≤ 100*lowLog S kh ∧ 100*(lowLog S kl+10000) ≤ 58*S := by decide +kernel
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩,lo,hi⟩ := cert
  have hl : 57*(S:ℝ) ≤ 100*(lowLog S kh:ℝ) := by exact_mod_cast lo
  have hu : 100*((lowLog S kl:ℝ)+10000) ≤ 58*(S:ℝ) := by exact_mod_cast hi
  have h₁ := (lowLog_bounds actual_series d e f).1
  have h₂ := (lowLog_bounds actual_series a b c).2
  have hs := Erdos708.ProductClock.Spos
  have h₃ := Real.log_le_log (by exact_mod_cast a : (0:ℝ) < kl) actual_kappa.1
  have h₄ := Real.log_le_log (mul_pos hs (Real.exp_pos _)) actual_kappa.2
  rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp] at h₃ h₄
  constructor
  · apply le_of_mul_le_mul_left _ hs
    linarith only [hl,h₁,mul_le_mul_of_nonneg_left h₄ hs.le]
  · apply le_of_mul_le_mul_left _ hs
    linarith only [hu,h₂,mul_le_mul_of_nonneg_left h₃ hs.le]

end Erdos708.Slim
