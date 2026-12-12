module
public import Erdos708.SlimProfile

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim

/-- Slope magnitude on the entire child interval. Crossing the
minus breakpoint allows the full jump [0,1]. -/
def floorSlope (i : Bool) (a b : Nat) : Nat :=
  if !i ∧ a < 800 then 0 else grad i b Nat.div D0 A0

def ceilSlope (i : Bool) (a b : Nat) : Nat :=
  if !i ∧ b < 800 then 0 else
  if !i ∧ a < 800 then S else grad i a up D1 A1

def leftEdge (i : Bool) (a : Nat) : Nat := if i then a else max 800 a

def ceilCurve (i : Bool) (a b : Nat) : Nat :=
  let v := leftEdge i a
  if !i ∧ b < 800 then 0 else
    up ((2*ceilSlope i v b + ceilSlope (!i) (v-400) (b-400))*400) v

def saved (i : Bool) (n : Nat) : Nat :=
  if 1210 ≤ n then floorSlope i (n-810) (n+11-800) else 0

def cold (i : Bool) (n : Nat) :=
  ceilCurve (!i) (n-410) (n+11-400)

def excess (i : Bool) (n : Nat) : Nat :=
  up ((n+65)*ceilCurve (!i) (n-400) (n+1-400)) 400 -
    3*floorSlope (!i) (n-400) (n+1-400) - saved i n

def cost (i : Bool) (n : Nat) : Nat :=
  up (8*ceilSlope (!i) (n-400) (n+1-400)) 100 +
    up (128*cold i n) 10000 + up (1004*hu (n-410)) 1000 +
    up (11*saved i n) 100000 + up (9*excess i n) 100

def valid (i : Bool) (n : Nat) : Bool :=
  if n < 1280 then decide (cost i n + 3*hu n < 6*grad i (n+1) Nat.div D0 A0)
  else decide (cost i n < 6*grad i (n+1) Nat.div D0 A0 + 5*hd (n+1))

end Erdos708.ProductClock.Moment
