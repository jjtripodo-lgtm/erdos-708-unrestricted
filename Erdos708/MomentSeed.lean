module
public import Erdos708.MomentChain
public import Erdos708.SlimAssembly

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section
variable {g f L : ℝ → ℝ} {κ z w : ℝ}

theorem initial_phase (hz : 3/20 ≤ z) :
    phase (w+1/2) z ≤ time (w+1/5) z := by
  unfold phase time
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem initial_compare (P : Delay g f) (i : Bool) (hz : 3/20 ≤ z)
    (ht : leftEnd i ≤ phase (w+1/2) z) :
    charge (level g f i) correction (w+1/5) z ≤ bound g f i 0 (w+1/2) z := by
  have h := initial_phase (w := w) hz
  have h0 : 0 ≤ z := by linarith
  unfold bound charge
  rw [zero_mul,sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left (P.mono ht h) h0)
    (mul_le_mul_of_nonneg_left (correction_mono h) (pow_nonneg h0 3))

theorem start_density (D : LogRules L) (HL : TableLogs L)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) :
    3/20 ≤ density 600 / κ ∧ density 600 / κ ≤ 5/32 := by
  have H := bracket (interpreted_table D HL (by decide : 108 ≤ 108)) hk
  constructor
  · apply le_trans _ H.lo
    rw [le_div_iff₀ kh_pos]
    have hc : 3*kh ≤ 20*(table 108).lo := by decide
    have hr : 3*(kh:ℝ) ≤ 20*(table 108).lo := by exact_mod_cast hc
    linarith only [hr]
  · apply H.hi.trans
    rw [div_le_iff₀ kl_pos]
    have hc : 32*(table 108).hi ≤ 5*kl := by decide
    have hr : 32*((table 108).hi:ℝ) ≤ 5*kl := by exact_mod_cast hc
    linarith only [hr]

theorem moment_start (D : LogRules L) (HL : TableLogs L)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (A : Compact.Profiles g f correction 2)
    (B : Compact.Profiles f g correction (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ) (Gd : GridBounds g f) (P : Delay g f) :
    CorrectBound g f (fun T ↦ L T + 1/2) 0 (density 600 / κ) (error (density 600) 600) := by
  have h := start_clock D HL hk A B init Gd
  have hz := (start_density D HL hk).1
  constructor
  · intro r T hT ht
    exact (h.lower r T hT).trans
      (initial_compare P false hz ht)
  · intro r T hT ht
    exact (h.upper r T hT (ht.trans (initial_phase hz))).trans
      (initial_compare P true hz ht)

end
end Erdos708.ProductClock.Moment
