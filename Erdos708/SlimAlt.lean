module
public import Erdos708.SlimChecks

@[expose] public section

/-! Alternate short bound: 2.6 times the reciprocal sum or
2.6 times the cubic log majorant plus .22/log p in parentheses. -/
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos708.Slim

def altCost (p j : Nat) : Nat :=
  if p < 41 then
    let r := oddPrimes.foldl (fun v q =>
      if p < q ∧ 8*loLog q ≤ (j+1)*S then v + up S q else v) 0
    up (13*r) 5
  else
    let z := 8*loLog p
    let t := (j+1)*S-z
    up (13*(50*t*(6*z*z-3*t*z+2*t*t)+11*8*6*S*z*z)*S) (5*50*6*z^3)

def altGrid (y : Grid) : Bool :=
  let p := y.p
  let a := 8*loLog p / S
  let b := up (12*hiLog p) S
  if p = 3 then true else
  decide (0 < a ∧ a ≤ b ∧ b ≤ 192) &&
  span a b (fun j =>
     decide (y.F j ≤ y.lo ∧ 8*loLog p ≤ (j+1)*S ∧ (j+1)*S-8*loLog p ≤ 8*loLog p ∧
       j*(y.lo-y.F j)/4 > altCost p j))

private theorem altPass : span 0 108 (fun i => altGrid (table (i+1))) = true := by
  decide +kernel

theorem altGrid_pass {i : Nat} (h : i < 108) : altGrid (table (i+1)) = true :=
  span_at altPass i (Nat.zero_le i) h

end Erdos708.Slim
