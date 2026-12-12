module
public import Erdos708.SlimSeries

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
namespace Erdos708.Slim
open Erdos708.ProductClock

/-- The exact scaled integer tests at n=1000 compare logarithms, so
there is no need to approximate the exponential. -/
private theorem brackets :
    (0 < kl ∧ kl ≤ S ∧ S ≤ 2*kl) ∧ (0 < kh ∧ kh ≤ S ∧ S ≤ 2*kh) ∧
    16000000 * (lowLog S kh + 10000 + hiLog 1000) + 8000*S ≤
      16000000*harm + S ∧
    8000000*(harm + 1000) + S ≤
      8000000*(lowLog S kl + loLog 1000) + 4000*S := by decide +kernel

private theorem harmonic_grid {H : ℕ → ℝ} (h₀ : H 0 = 0)
    (hs : ∀ n : ℕ, H (n+1) = H n + 1/(n+1:ℝ)) (n : ℕ) :
    let a := nsum (fun i => S/(i+1)) n
    (a:ℝ) ≤ S*H n ∧ S*H n ≤ a + (n:ℝ) := by
  dsimp only
  induction n with
  | zero => simp [nsum,h₀]
  | succ n ih =>
    have hl := round_down S (n+1) (Nat.succ_pos n)
    have h₁ := Nat.mod_add_div S (n+1)
    rw [Nat.mul_comm (n+1)] at h₁
    have h₂ : S % (n+1) < n+1 := Nat.mod_lt S (Nat.succ_pos n)
    have hr : S ≤ (S/(n+1)+1)*(n+1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hu : (S:ℝ)/((n+1:ℕ):ℝ) ≤ ((S/(n+1):ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast Nat.succ_pos n : (0:ℝ) < (↑(n+1:ℕ):ℝ))).mpr
      exact_mod_cast hr
    rw [nsum,hs,Nat.cast_add,Nat.cast_succ,mul_add,← mul_div_assoc,mul_one]
    rw [Nat.cast_succ] at hl hu
    exact ⟨by linarith only [ih.1,hl],by linarith only [ih.2,hu]⟩

/-- The exponential is characterized by its log. Only the harmonic
correction bounds and elementary log laws are used. -/
theorem kappa_of_correction {L : ℝ → ℝ} (hL : LogSeries L) (hmono : StrictMonoOn L {x | 0 < x})
    {κ γ : ℝ} (hκ : 0 < κ) (he : L κ = -γ)
    {H : ℕ → ℝ} (h₀ : H 0 = 0) (hs : ∀ n : ℕ, H (n+1) = H n + 1/(n+1:ℝ))
    (hc : H 1000 - L 1000 - 1/2000 + 1/16000000 ≤ γ ∧
      γ ≤ H 1000 - L 1000 - 1/2000 + 1/8000000) :
    (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh := by
  obtain ⟨⟨hl,hl',hl''⟩,⟨hu,hu',hu''⟩,hb,ha⟩ := brackets
  have h₁ := (lowLog_bounds hL hl hl' hl'').1
  have h₂ := (lowLog_bounds hL hu hu' hu'').2
  have h₃ := log_bounds hL (show 1 ≤ 1000 by decide) le_rfl
  have h₄ : (harm:ℝ) ≤ S*H 1000 ∧ S*H 1000 ≤ harm + (↑(1000:ℕ):ℝ) :=
    harmonic_grid h₀ hs 1000
  have hal : (8000000:ℝ)*(harm+1000) + S ≤ 8000000*(↑(lowLog S kl)+↑(loLog 1000)) + 4000*S :=
    by exact_mod_cast ha
  have hbu : (16000000:ℝ)*(↑(lowLog S kh)+10000+↑(hiLog 1000)) + 8000*S ≤
      16000000*harm + S := by exact_mod_cast hb
  have hlκ : (0:ℝ) < kl := by exact_mod_cast hl
  have huκ : (0:ℝ) < kh := by exact_mod_cast hu
  have hp := mul_pos Spos hκ
  have heq : L ((S:ℝ)*κ) = L S - γ := by
    have h := hL.div hp Spos
    rw [mul_div_cancel_left₀ _ Spos.ne',he] at h
    linarith only [h]
  have h5 := (div_le_iff₀ Spos).mp h₃.1
  have h6 := (le_div_iff₀ Spos).mp h₃.2
  rw [Nat.cast_ofNat] at h5 h6
  rw [Nat.cast_ofNat] at h₄
  constructor
  · by_contra! hn
    have hh := hmono hp hlκ hn
    rw [heq] at hh
    linarith only [mul_lt_mul_of_pos_left hh Spos,h₁,h₄.2,h5,hal,mul_le_mul_of_nonneg_left hc.2 Spos.le]
  · by_contra! hn
    have hh := hmono huκ hp hn
    rw [heq] at hh
    linarith only [mul_lt_mul_of_pos_left hh Spos,h₂,h₄.1,h6,hbu,mul_le_mul_of_nonneg_left hc.1 Spos.le]

end Erdos708.Slim
