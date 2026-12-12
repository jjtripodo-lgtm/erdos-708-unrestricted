module
public import Erdos708.ClockGrid

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
noncomputable def knot (g : ℝ → ℝ) (n : ℕ) := g ((n:ℝ)/400)
def Trap (g f : ℝ → ℝ) : Prop := ∀ n : ℕ, 800 ≤ n → n < 3600 →
  (n:ℝ)*knot g n - (knot f (n-400) + knot f (n-400+1))/2 ≤
    ((n:ℝ)+1)*knot g (n+1) ∧
  ((n:ℝ)+1)*knot g (n+1) ≤
    (n:ℝ)*knot g n - (knot f (n-400) + knot f (n-400+1))/2 + 1/(3*400^2)
end Erdos708.Slim
