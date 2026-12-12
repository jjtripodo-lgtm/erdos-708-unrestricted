module
public import Erdos708.VCore

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section


structure SmallCounts (L : ℝ → ℝ) : Prop where
  tiny : ∀ n : ℕ, 5 ≤ n → n < 300 → pc n * L n ≤ 126/100*n
  medium : ∀ n : ℕ, 300 ≤ n → n ≤ 30000 → pc n * L n ≤ 122/100*n
  start : pc 30000 * L 30000 ≤ 112/100*30000
  low : ∀ n : ℕ, 27 ≤ n → n ≤ 30000 → (n:ℝ) ≤ pc n * L n


end
end Erdos708.ProductClock.Recip

