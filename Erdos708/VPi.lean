module
public import Erdos708.VSmallCounts
public import Erdos708.VLevels

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}


def strong (L : ℝ → ℝ) (κ : ℝ) (n : ℕ) :=
  pc n ≤ 112/100*((n:ℝ)/L n) + n*(mass L n - lower L κ (L n)) ∧
  95/100*((n:ℝ)/L n) + ((n:ℝ)-1)*(mass L n - upper L κ (L n)) ≤ pc n

theorem start (D : LogRules L) (E : Compact.Estimates κ L)
    (M : Marks L) (S : SmallProducts κ L) (C : SmallCounts L) : strong L κ 30000 := by
  have hl := lower_at D E (n:=30000) (by decide)
  have hu := upper_at D E M S (n:=30000) (by decide)
  have hc := C.low 30000 (by decide) le_rfl
  have hb := C.start
  have hv := M.l30000.1
  have hv0 : 0 < L 30000 := by linarith
  unfold strong
  norm_num only [Nat.cast_ofNat] at hl hu hc ⊢
  have h1 : pc 30000 ≤ 112/100*(30000/L 30000) := by
    rw [←mul_div_assoc,le_div_iff₀ hv0]
    exact hb
  have h2 : 30000/L 30000 ≤ pc 30000 := (div_le_iff₀ hv0).mpr hc
  exact ⟨by linarith only [h1,hl],by linarith only [h2,hu,show 0 ≤ (30000:ℝ)/L 30000 by positivity]⟩

theorem advance (D : LogRules L) (E : Compact.Estimates κ L)
    (M : Marks L) (S : SmallProducts κ L) (hn : 30000 ≤ n)
    (ih : strong L κ n) : strong L κ (n+1) := by
  have hl := lower_at D E (show 600 ≤ n by omega)
  have hu := upper_at D E M S (show 599 ≤ n by omega)
  have ha : (30000:ℝ) ≤ n := by exact_mod_cast hn
  have hx := M.l30000.1.trans (D.mono (by norm_num) ha)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hy := D.mono hn0 (show (n:ℝ) ≤ n+1 by linarith)
  obtain ⟨h1,h2⟩ := contrast D hn0 (show (0:ℝ)<n+1 by linarith)
  rw [add_sub_cancel_left] at h1 h2
  have hf := lower_rate (κ:=κ) D hx hy ha h2
  have hg := upper_rate (κ:=κ) D hx hy ha h1
  obtain ⟨hs,ht,_⟩ := step D n
  unfold strong at *
  push_cast
  constructor
  · linarith only [ih.1,ht,hf,hl]
  · linarith only [ih.2,hs,hg,hu]

theorem potentials (D : LogRules L) (E : Compact.Estimates κ L)
    (M : Marks L) (S : SmallProducts κ L) (C : SmallCounts L) (hn : 30000 ≤ n) :
    strong L κ n := by
  induction n, hn using Nat.le_induction with
  | base => exact start D E M S C
  | succ _ h ih => exact advance D E M S h ih


end
end Erdos708.ProductClock.Recip

