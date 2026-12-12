module
public import Erdos708.SlimTables

@[expose] public section

/-!
Kernel arithmetic, not the continuous comparison. D0/D1 are lower/upper
enclosures of the minus profile; A0/A1 enclose the plus profile.
Scale S = 10^16; knots n/G with G=400.
-/
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos708.Slim
def G : Nat := 400
def R : Nat := 1280
def c : Nat := 85*S/1000
def hd (n : Nat) := if n ≤ R then c else c*R^8/n^8
def hu (n : Nat) := if n ≤ R then c else up (c*R^8) (n^8)
def ini (n : Nat) : Bool :=
  decide (D0 n = kl ∧ D1 n = kh) &&
    if n < 380 then decide (A0 n = 0 ∧ A1 n = 0)
    else decide (A0 n = 2*G*S/n-kh ∧ A1 n = up (2*G*S) n - kl)
def trapezoid (l u a b : Nat → Nat) (n : Nat) : Bool :=
  let q := n-G
  let lo := (n*l n - up (b q + b (q+1)) 2)/(n+1)
  let pos := n*u n + up S (3*G^2)
  let neg := (a q + a (q+1))/2
  decide (l (n+1) = lo ∧ neg ≤ pos ∧ u (n+1) = up (pos-neg) (n+1) ∧ l (n+1) ≤ u (n+1))
def recStep (n : Nat) : Bool :=
  trapezoid D0 D1 A0 A1 n && trapezoid A0 A1 D0 D1 n
def ladder : Bool := span 0 801 ini && span 800 3600 recStep
def grad (plus : Bool) (n : Nat) (d : Nat → Nat → Nat) (minusF plusF : Nat → Nat) :=
  if !plus && n < 800 then 0 else
  if plus && n ≤ 1200 then d (2*S*G*G) (n*n) else
  if plus then d (G*(plusF n + minusF (n-G))) n
  else d (G*(minusF n + plusF (n-G))) n
def cell (plus : Bool) (n : Nat) : Bool :=
  let m := n - 406
  let f := grad plus (n+1) Nat.div D0 A0
  let loss := if plus && m < 800 && 800 ≤ n+1-G then S else grad (!plus) m up D1 A1
  let right := up (52*loss) 100 + up (1004*hu m) 1000
  if n < R then decide (8*f > right + 3*hu n)
  else decide (8*f + 5*hd (n+1) > right)
def differential : Bool :=
  span 800 3600 (cell false) && span 380 3600 (cell true)
def decay : Bool :=
  span 2760 3200 (fun n => decide ((D1 n+A1 n)*(n+1)^8 < 100*S*G^8)) &&
  decide (8^8 < 8*7^8 ∧ 85*32^8 > 900*1000*10^8 ∧
      9000^8 < 3*7985^8 ∧ 9000^8 < 8*6985^8)
theorem ladder_pass : ladder = true := by decide +kernel
theorem differential_pass : differential = true := by decide +kernel
theorem decay_pass : decay = true := by decide +kernel
end Erdos708.Slim
