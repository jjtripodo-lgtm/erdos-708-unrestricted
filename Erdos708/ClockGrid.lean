module
public import Erdos708.SlimTables
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim

/-- Compact interval enclosures, with the minus profile indexed from
zero and the upper profile from 19/20. All divisions here are real. -/
structure GridBounds (g f : ℝ → ℝ) : Prop where
  minus : ∀ n : ℕ, n ≤ 3600 →
    (D0 n : ℝ) ≤ S * g ((n : ℝ)/400) ∧ S * g ((n : ℝ)/400) ≤ D1 n
  plus : ∀ n : ℕ, 380 ≤ n → n ≤ 3600 →
    (A0 n : ℝ) ≤ S * f ((n : ℝ)/400) ∧ S * f ((n : ℝ)/400) ≤ A1 n
end Erdos708.Slim
