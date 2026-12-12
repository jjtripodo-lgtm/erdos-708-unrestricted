module
public import Erdos708.SlimGrid

@[expose] public section

/-! Raw witness obligations for the finite part of SLIM. -/
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos708.Slim

theorem ball_at {p : Nat → Bool} {n i : Nat} (hp : ball p n = true)
    (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ball, Bool.and_eq_true] at hp
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · exact h.symm ▸ hp.1
    · exact ih hp.2 h

def Segment (p : Nat → Bool) (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → p i = true
theorem span_at {a b : Nat} {p : Nat → Bool} (h : span a b p = true) :
    Segment p a b := by
  intro i ha hb
  have he : i-a < b-a := by omega
  have hu := ball_at (p := fun j => p (a+j)) h he
  simpa only [Nat.add_sub_of_le ha] using hu

theorem segJoin {a b c : Nat} {p : Nat → Bool}
    (h : Segment p a b) (k : Segment p b c) : Segment p a c := by
  intro i ha hc
  by_cases hh : i < b
  · exact h i ha hh
  · exact k i (Nat.le_of_not_lt hh) hc

def initGrid : Bool :=
  let x := table 0
  decide (x.p = 2 ∧ x.lo = S/2 ∧ x.hi = S/2 ∧ x.F8 = x.F 192 ∧ x.U8 = x.U 192) &&
  span 0 193 (fun j => decide (x.F j = up (S*100000^j) (128402^j) ∧ x.U j = x.F j))
def jump (p : Nat) : Nat := up (4*hiLog p) S
def updateCell (x y : Grid) (j : Nat) : Bool :=
  let s := jump y.p
  if j < s then decide (y.F j = y.hi ∧ y.U j = x.U j + up x.hi y.p)
  else decide (y.U j = x.U j + up (x.F (j-s)) y.p ∧
               y.F j = min y.hi (x.F j + up (x.U (j-s)) y.p))

def tailStep (x y : Grid) : Bool :=
  let s := jump y.p
  let m := (48*S)^8
  let n := y.p*(48*S-hiLog y.p)^8
  decide (s ≤ 192 ∧ hiLog y.p < 48*S ∧
    y.U8 = x.U8 + up (m*max x.F8 (x.F (192-s))) n ∧
    y.F8 = x.F8 + up (m*max x.U8 (x.U (192-s))) n)

def shortCost (p j : Nat) : Nat :=
  if p < 41 then
    let r := oddPrimes.foldl (fun v q =>
      if p < q ∧ 8*loLog q ≤ (j+1)*S then v + up S q else v) 0
    up (2*(j+12)*r) j
  else
    let z := 8*loLog p
    let t := (j+1)*S-z
    up ((j+12)*(6*t*z*z-3*t*t*z+2*t^3+9*64*S*S*z)*S) (3*j*z^3)

def shortGrid (y : Grid) : Bool :=
  let p := y.p
  let a := 8*loLog p / S
  let b := up (12*hiLog p) S
  if p = 3 then true else
  decide (0 < a ∧ a ≤ b ∧ b ≤ 192) &&
  span a b (fun j =>
     decide (y.F j ≤ y.lo ∧ 8*loLog p ≤ (j+1)*S ∧ (j+1)*S-8*loLog p ≤ 8*loLog p ∧
       j*(y.lo-y.F j)/4 > shortCost p j))

def longGrid (y : Grid) : Bool :=
  decide (5*48*(y.F8+y.U8) < 3*S) &&
  span (12*loLog y.p / S) 193 (fun j => decide (5*(j+1)*(y.F j+y.U j) < 12*S))

def gridStep (i : Nat) : Bool :=
  let x := table i
  let y := table (i+1)
  decide (y.p = oddPrimes[i]! ∧ x.p < y.p ∧ y.lo = x.lo*(y.p-1)/y.p ∧
    y.hi = up (x.hi*(y.p-1)) y.p ∧ 0 < y.lo ∧ y.lo ≤ y.hi) &&
  tailStep x y && shortGrid y && longGrid y && span 0 193 (updateCell x y)

theorem initGrid_pass : initGrid = true := by decide +kernel
end Erdos708.Slim
