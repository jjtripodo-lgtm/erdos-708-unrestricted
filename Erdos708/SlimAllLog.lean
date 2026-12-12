module
public import Erdos708.SlimSeries

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock

def binaryLo (x : ℕ) := lowLog x (2^x.log2) + x.log2*lowLog 2 1
def binaryHi (x : ℕ) := binaryLo x + 10000*(x.log2+1)

/-- Unlike the short sieve table, this version applies at all sizes. -/
theorem binary_bounds {L : ℝ → ℝ} (H : LogSeries L) {x : ℕ} (hx : 0 < x) :
    (binaryLo x:ℝ)/S ≤ L x ∧ L x ≤ (binaryHi x:ℝ)/S := by
  have h := Nat.log2_self_le hx.ne'
  have h' : x ≤ 2*2^x.log2 := by
    simpa only [pow_succ, mul_comm] using (Nat.lt_log2_self (n := x)).le
  have hm := lowLog_bounds H (Nat.pow_pos (by decide : 0 < 2)) h h'
  have hd := lowLog_bounds H (show 0 < 1 from by decide)
    (show 1 ≤ 2 from by decide) (by decide)
  have h1 := H.pow 0
  norm_num at h1
  rw [Nat.cast_pow,Nat.cast_ofNat,H.pow] at hm
  rw [Nat.cast_ofNat,Nat.cast_one,h1,sub_zero] at hd
  have hn : 0 ≤ (x.log2:ℝ) := Nat.cast_nonneg _
  constructor
  · apply (div_le_iff₀ Spos).mpr
    unfold binaryLo
    push_cast
    linarith only [hm.1,mul_le_mul_of_nonneg_left hd.1 hn]
  · apply (le_div_iff₀ Spos).mpr
    unfold binaryHi binaryLo
    push_cast
    linarith only [hm.2,mul_le_mul_of_nonneg_left hd.2 hn]

theorem log_ratio {L : ℝ → ℝ} (H : LogSeries L)
    (hmono : StrictMonoOn L {x | 0 < x})
    (hsub : ∀ {x : ℝ}, 0 < x → L x ≤ x - 1)
    {a b : ℝ} (ha : 5 ≤ a) (hab : a ≤ b) : L b / b ≤ L a / a := by
  have h₁ : 0 < a := by linarith
  have h₂ := h₁.trans_le hab
  have h₅ : (1:ℝ) ≤ L 5 := by
    have hq := (log_bounds H (show 1 ≤ 5 by decide) (by decide)).1
    rw [Nat.cast_ofNat] at hq
    apply le_trans _ hq
    rw [le_div_iff₀ Spos,one_mul]
    exact_mod_cast (by decide +kernel : S ≤ loLog 5)
  have hₐ := h₅.trans (hmono.monotoneOn (by change (0:ℝ) < 5; norm_num) h₁ ha)
  have h := hsub (div_pos h₂ h₁)
  rw [H.div h₂ h₁, le_sub_iff_add_le] at h
  have hh := (le_div_iff₀ h₁).mp h
  apply (div_le_div_iff₀ h₂ h₁).mpr
  linarith only [hh, mul_le_mul_of_nonneg_right hₐ (sub_nonneg.mpr hab)]

end Erdos708.Slim
