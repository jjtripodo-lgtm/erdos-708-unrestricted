module
public import Erdos708.RampPrimeTest
public import Erdos708.SlimBase

@[expose] public section

set_option warningAsError true
set_option maxRecDepth 50000
namespace Erdos708.ElementaryRamp

def scale := Erdos708.Slim.S
def limit : ℕ := 250000
def logLo (p : ℕ) :=
  Erdos708.Slim.lowLog p (2^p.log2) + p.log2 * Erdos708.Slim.lowLog 2 1
def logHi (p : ℕ) := logLo p + 10000*(p.log2+1)
def ceilD (a b : ℕ) := (a+b-1)/b

structure RawState where
  vlo : ℕ
  vhi : ℕ
  klo : ℕ
  khi : ℕ
  rlo : ℕ
  rhi : ℕ
  dlo : ℕ
  dhi : ℕ
deriving DecidableEq, Repr

def initial : RawState := ⟨scale,scale,0,0,0,0,0,0⟩

/-- The prime powers can stop at exponent 18 since 2^18 > 250000. -/
def addPowers (p l h : ℕ) : ℕ → ℕ → ℕ → RawState → RawState
  | 0, _, _, s => s
  | k+1, a, q, s =>
    if q > limit then s else
      addPowers p l h k (a+1) (q*p)
        ⟨s.vlo, s.vhi, s.klo, s.khi, s.rlo+l/q, s.rhi+ceilD h q,
         s.dlo+l*(logLo limit-a*h)/(q*scale), s.dhi+ceilD (h*(logHi limit-a*l)) (q*scale)⟩

def rawStep (s : RawState) (p : ℕ) : RawState × Bool :=
  let l := logLo p
  let h := logHi p
  let vl := s.vlo*(p-1)/p
  let vh := ceilD (s.vhi*(p-1)) p
  let t := 64*scale
  let klo := s.klo+(if 600 < p then t/(1000*p) else 0)
  let khi := s.khi+(if 600 < p then ceilD t (1000*p) else 0)
  let good := decide (600 < p →
    h*s.vhi ≤ 5614589688958881*scale ∧
    5614595303608086*scale ≤ (l+6*scale/100)*vl)
  (addPowers p l h 18 1 p {s with vlo := vl,vhi := vh,klo := klo,khi := khi},good)

def noPrime (a b : ℕ) : Bool :=
  (List.range (b-a)).all fun j ↦ !(fastPrime (a+j))

def numericalPage : RawState → List ℕ → RawState × Bool
  | s, [] => (s,true)
  | s, p::ps =>
    let t := rawStep s p
    let r := numericalPage t.1 ps
    (r.1,t.2 && r.2)

def enumerationPage : ℕ → List ℕ → Bool
  | _, [] => true
  | a, p::ps =>
    decide (a < p ∧ p ≤ limit) && fastPrime p && noPrime (a+1) p && enumerationPage p ps

structure Batch where
  prev : ℕ
  start : RawState
  primes : List ℕ
  last : ℕ
  finish : RawState

def Batch.checked (b : Batch) : Prop :=
  numericalPage b.start b.primes = (b.finish,true) ∧
    enumerationPage b.prev b.primes = true ∧
    b.primes.getLast? = some b.last

instance (b : Batch) : Decidable b.checked := by
  unfold Batch.checked
  infer_instance

theorem final_gap : noPrime 249990 250001 = true := by decide +kernel
theorem max_power_endpoint : (2:ℕ)^18 > limit := by decide +kernel

end Erdos708.ElementaryRamp
