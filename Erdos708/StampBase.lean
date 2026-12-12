module
public import Erdos708.RampRawData

@[expose] public section

set_option warningAsError true
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp

structure State where
  last : ℕ
  count : ℕ
  low : ℕ
  high : ℕ
  size : ℕ
deriving DecidableEq

abbrev Mark := ℕ × ℕ
def value (r : Mark) := r.1 ^ r.2

def initial : State := ⟨1,0,0,0,0⟩

def step (s : State) (r : Mark) : State :=
  ⟨value r, s.count + (if r.2 = 1 then 1 else 0),
   s.low + logLo r.1 / value r, s.high + ceilD (logHi r.1) (value r), s.size+1⟩

def covers (s : State) (b : ℕ) : Bool := decide (41 ≤ b →
    41 ≤ s.last ∧
    100 * (s.high) + 47 * scale ≤ 100 * logLo s.last ∧
    100 * logHi b ≤ 100*s.low + 68 * scale ∧
    10 * s.count * logHi b ≤ 13 * s.last * scale ∧
    9 * b * scale ≤ 10 * s.count * logLo s.last)

def valid (s : State) (r : Mark) : Bool :=
  fastPrime r.1 && decide (0 < r.2 ∧ s.last < value r ∧ value r ≤ limit) &&
  covers s (value r-1)

def run : State → List Mark → State × Bool
  | s, [] => (s,true)
  | s, r::rs =>
    let v := run (step s r) rs
    (v.1, valid s r && v.2)

structure Chunk where
  start : State
  data : List Mark
  stop : State

def Chunk.good (c : Chunk) : Prop := run c.start c.data = (c.stop,true)
instance (c : Chunk) : Decidable c.good := by unfold Chunk.good; infer_instance

def linked : State → List Chunk → State → Bool
  | a, [], b => decide (a=b)
  | a, c::cs, b => decide (a=c.start) && linked c.stop cs b

theorem run_append (s : State) (xs ys : List Mark) :
    run s (xs++ys) = ((run (run s xs).1 ys).1,(run s xs).2 && (run (run s xs).1 ys).2) := by
  induction xs generalizing s <;> simp [run,Bool.and_assoc, *]

theorem chain {a b : State} {cs : List Chunk} (hc : List.Forall Chunk.good cs)
    (hl : linked a cs b = true) : run a (cs.flatMap Chunk.data) = (b,true) := by
  induction cs generalizing a with
  | nil =>
    simp only [linked,decide_eq_true_eq] at hl
    subst b
    rfl
  | cons c cs ih =>
    simp only [linked,Bool.and_eq_true,decide_eq_true_eq] at hl
    obtain ⟨hf,hcs⟩ := (List.forall_cons _ _ _).mp hc
    unfold Chunk.good at hf
    rw [hl.1,List.flatMap_cons,run_append,hf]
    simp [ih hcs hl.2]

end Erdos708.Stamps
