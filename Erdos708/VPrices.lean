module
public import Erdos708.VPi

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}


theorem gap (hx : 103/10 ≤ x) :
    upper L κ x - lower L κ x ≤ 1/10 / x := by
  have hx0 : 0 < x := by linarith
  unfold upper lower
  rw [show 1/(2*x^2) = 1/2/x^2 by ring]
  have h : (51/100 + 1/2)/x^2 ≤ 1/10 / x := by
    rw [div_le_div_iff₀ (by positivity) hx0]
    nlinarith
  rw [add_div] at h
  linarith only [h]

theorem price (D : LogRules L) (E : Compact.Estimates κ L)
    (M : Marks L) (S : SmallProducts κ L) (C : SmallCounts L) (hn : 30000 ≤ n) :
    85/100*n ≤ pc n * L n ∧ pc n * L n ≤ 122/100*n := by
  obtain ⟨h1,h2⟩ := potentials D E M S C hn
  have ha : (30000:ℝ) ≤ n := by exact_mod_cast hn
  have hx := M.l30000.1.trans (D.mono (by norm_num) ha)
  have hx0 : 0 < L n := by linarith
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hlo := lower_at D E (show 600 ≤ n by omega)
  have hhi := upper_at D E M S (show 599 ≤ n by omega)
  have hu := mul_le_mul_of_nonneg_left (gap (L:=L) (κ:=κ) hx) hn0
  rw [show (n:ℝ)*(1/10/L n)=1/10*((n:ℝ)/L n) by ring] at hu
  constructor
  · rw [← div_le_iff₀ hx0,mul_div_assoc]
    linarith only [h2,hhi,hu,mul_le_mul_of_nonneg_left hlo hn0]
  rw [← le_div_iff₀ hx0,mul_div_assoc]
  linarith only [h1,hu,mul_le_mul_of_nonneg_left hhi hn0]

theorem price_floor (D : LogRules L) (hy : 5 ≤ y)
    (hc : pc ⌊y⌋₊ * L ⌊y⌋₊ ≤ a * ⌊y⌋₊) :
    (below y).card * L y ≤ a*y := by
  let n := ⌊y⌋₊
  have hn : (5:ℝ) ≤ n := by
    have : 5 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hy)
    exact_mod_cast this
  have hn0 : 0 < (n:ℝ) := by linarith
  have hn1 : 1 ≤ L n := by
    have h1 := (contrast D (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2)).1
    have h2 := D.mono (by norm_num : (0:ℝ)<2*2) (show (2:ℝ)*2 ≤ n by linarith)
    rw [D.mul (by norm_num) (by norm_num)] at h2
    linarith only [one D,h1,h2]
  have hle : (n:ℝ) ≤ y := Nat.floor_le (by linarith)
  have hlog : L y ≤ L n * (y/n) := by
    have ht := D.tangent hn0 (show 0 < y by linarith)
    have hf : 1 ≤ y/n := (one_le_div hn0).mpr hle
    nlinarith only [ht,hf,hn1]
  rw [below_floor y]
  change pc n * L y ≤ a*y
  apply (mul_le_mul_of_nonneg_left hlog (show 0 ≤ pc n from Nat.cast_nonneg _)).trans
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_right hc (show 0 ≤ y/n by positivity)).trans
  change a * n * (y/n) ≤ a*y
  rw [mul_assoc,mul_div_cancel₀ _ hn0.ne']


end
end Erdos708.ProductClock.Recip

