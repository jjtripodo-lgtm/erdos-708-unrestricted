module
public import Erdos708.SlimBase
public import Erdos708.VEnvelope

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}


open Erdos708.Slim

def LocalLogs (L : ℝ → ℝ) := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 →
  (loLog n:ℝ)/S ≤ L n ∧ L n ≤ (hiLog n:ℝ)/S

theorem LocalLogs.low (h : LocalLogs L) {n a b : ℕ} (hn : 1 ≤ n) (hu : n ≤ 1000)
    (hb : 0 < b) (he : a*S ≤ loLog n*b) : (a:ℝ)/b ≤ L n := by
  apply le_trans _ (h n hn hu).1
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by norm_num [S])]
  exact_mod_cast he

theorem LocalLogs.high (h : LocalLogs L) {n a b : ℕ} (hn : 1 ≤ n) (hu : n ≤ 1000)
    (hb : 0 < b) (he : hiLog n*b ≤ a*S) : L n ≤ (a:ℝ)/b := by
  apply (h n hn hu).2.trans
  rw [div_le_div_iff₀ (by norm_num [S]) (by exact_mod_cast hb)]
  exact_mod_cast he

theorem LocalLogs.three (h : LocalLogs L) : L 3 ≤ 11/10 := by
  simpa using h.high (n:=3) (a:=11) (b:=10) (by decide) (by decide)
    (by decide) (by decide +kernel)

theorem LocalLogs.marks (h : LocalLogs L) (D : LogRules L) : Marks L := by
  constructor
  · simpa using h.low (n:=41) (a:=3) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  · simpa using h.low (n:=599) (a:=6) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  · have hu := h.high (n:=300) (a:=571) (b:=100) (by decide) (by decide) (by decide) (by decide +kernel)
    norm_num at hu
    linarith
  · simpa using h.high (n:=600) (a:=32) (b:=5) (by decide) (by decide) (by decide) (by decide +kernel)
  have h1 := h.low (n:=300) (a:=570) (b:=100) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 := h.low (n:=100) (a:=460) (b:=100) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 := h.high (n:=300) (a:=6) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  have h4 := h.high (n:=100) (a:=5) (b:=1) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h1 h2 h3 h4
  rw [show (30000:ℝ) = 300*100 by norm_num,D.mul (by norm_num) (by norm_num)]
  constructor <;> linarith


end
end Erdos708.ProductClock.Recip

