module
public import Erdos708.SlimProfile
public import Erdos708.SlimChecks

@[expose] public section

/-! Cleared denominators at the initial prime clock. -/
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos708.Slim
def bndIndex (j : Nat) : Nat :=
  up (G*(table 108).hi*(5*kl*(j+1)+4*kl+160*(table 108).hi)) (20*kl^2)
def bndCell (plus : Bool) (j : Nat) : Bool :=
  let n := bndIndex j
  let x := table 108
  let e := if plus then x.U j else x.F j
  let g := if plus then A0 n else D0 n
  if n < (if plus then 380 else 800) then true else
  decide (n ≤ 3600 ∧ e*kh^3 < g*x.lo*kh^2 + hd n*x.lo^3)
def bndTail (e : Nat) : Bool :=
  let x := table 108
  decide (e*kh^3*(x.hi*(241*kl+40*x.hi))^8 < c*x.lo^3*(16*kl^2)^8)
def clockBoundary : Bool :=
  let x := table 108
  decide (6*x.hi < kl ∧ kl*x.lo ≤ kh*x.hi ∧ kh < 10*x.lo) &&
    span 0 192 (bndCell false) && span 0 192 (bndCell true) &&
    bndTail x.U8 && bndTail x.F8
theorem clockBoundary_pass : clockBoundary = true := by decide +kernel
end Erdos708.Slim
