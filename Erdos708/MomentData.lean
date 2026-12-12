module
public import Erdos708.MomentBasic

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
noncomputable section

def curvature (g f : ℝ → ℝ) (i : Bool) (t : ℝ) : ℝ :=
  if !i ∧ t < 2 then 0 else
    (2*slope g f i t + slope g f (!i) (t-1))/t

/-- Local signed-moment compensation. M is the curvature upper bound
on the child interval, L the optionally retained lower credit. -/
def Controls (g f : ℝ → ℝ) (i : Bool) (t : ℝ) : Prop :=
  ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
   (∀ u : ℝ, t-1-25/1000 ≤ u → u ≤ t-1+25/1000 →
      curvature g f (!i) u ≤ M) ∧
   (L = 0 ∨ (t ≤ 9 ∧ 2 ≤ t-1-25/1000 ∧
    ∀ u : ℝ, t-1-25/1000 ≤ u → u ≤ t-1+25/1000 →
      L ≤ slope g f i (u-1))) ∧
   8/100*slope g f (!i) (t-1) + 128/10000*M +
      1004/1000*correction (t-1-25/1000) + 11/100000*L +
      9/100*max ((t+16/100)*curvature g f (!i) (t-1) -
        3*slope g f (!i) (t-1) - L) 0 <
      6*slope g f i t - 3*correction t + t*decay t
end
end Erdos708.ProductClock.Moment
