module
public import Erdos708.FloorBlocks

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

namespace Block
def atomTail (s : ℤ) (r : Row) :=
  if r.triangle then (s:ℝ)*wt r/2+max 0 (-(s:ℝ)*wt r)*k r/2400
  else max 0 ((s:ℝ)*wt r)

def tail (D : List Row) (s : ℤ) := (D.map (atomTail s)).sum

def TailBound : Prop :=
  ∀ {D : List Row}, good D → ∀ {s : ℤ}, |(s:ℝ)| ≤ 1 →
  ∀ {r R : ℝ} {f : ℝ → ℝ}, (∀ t : ℝ, 300 < t → (s:ℝ)*(f t-r*t) ≤ R) →
    |r-sl D| ≤ 1/4000000 →
    ∀ t : ℝ, 300 < t → (s:ℝ)*(f t-(value D t+(r-sl D)*floorK 1 t)) ≤ R+1/4000000+tail D s
end Block
end
end Erdos708.FloorKernels
