module
public import Erdos708.SlimInitLog

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {L : ℝ → ℝ}

theorem initial_rounded (j : ℕ) :
    1/(128402/100000:ℝ)^j ≤ val (up (S*100000^j) (128402^j)) := by
  have hb : 0 < (128402:ℕ)^j := by positivity
  refine le_trans ?_ (val_up _ hb)
  rw [val_mul]
  have hv : val S = 1 := div_self S_pos.ne'
  rw [hv,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_mul,one_div,inv_div]

theorem initial_cell (D : LogRules L) (j : ℕ) {T : ℝ} (hT : 0 < T)
    (hw : (j:ℝ) ≤ 4 * L T) :
    1/T ≤ val (up (S*100000^j) (128402^j)) := by
  apply le_trans _ (initial_rounded j)
  apply one_div_le_one_div_of_le (by positivity)
  apply (D.compare (by positivity) hT).mp
  rw [log_power D (by norm_num)]
  linarith only [hw,mul_le_mul_of_nonneg_left (init_calibration D) (Nat.cast_nonneg j)]

theorem initial_tail (D : LogRules L) {T : ℝ} (hT : 0 < T)
    (hw : (192:ℝ) ≤ 4 * L T) :
    1/T * (4*L T/192)^8 ≤ val (up (S*100000^192) (128402^192)) := by
  have hw' : 0 < (4*L T/192) := by linarith
  apply le_trans _ (initial_rounded 192)
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hT (by positivity),one_mul]
  apply (D.compare (by positivity) hT).mp
  rw [D.mul (by positivity) (by positivity),log_power D hw',log_power D (by norm_num)]
  have ht := D.tangent (by norm_num : (0:ℝ)<1) hw'
  rw [log_one D] at ht
  linarith only [ht,hw,init_calibration D]

theorem interpreted_start (D : LogRules L) : Interpreted L (table 0) := by
  have h := initGrid_pass
  simp only [initGrid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,hl,hh,hf,hu⟩,hc⟩ := h
  have half : val (S/2) = 1/2 := by norm_num [val,S]
  refine ⟨by rw [hl,hp,density_two,half],by rw [hh,hp,density_two,half],?_⟩
  rw [hp]
  apply Envelope.start
  · intro j hj T hT hw
    obtain ⟨hf',hu'⟩ := of_decide_eq_true (span_at hc j (Nat.zero_le _) (by omega))
    rw [hu',hf']
    norm_num only [Nat.cast_ofNat] at hw
    exact ⟨initial_cell D j hT hw,initial_cell D j hT hw⟩
  · intro T hT hw
    obtain ⟨hf',hu'⟩ := of_decide_eq_true (span_at hc 192 (Nat.zero_le _) (by omega))
    rw [hf,hu,hu',hf']
    norm_num only [Nat.cast_ofNat] at hw ⊢
    exact ⟨initial_tail D hT hw,initial_tail D hT hw⟩

end
end Erdos708.Slim
