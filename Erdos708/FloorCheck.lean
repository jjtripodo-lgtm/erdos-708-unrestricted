module
public import Erdos708.FloorInputs
public import Erdos708.SlimAllLog

@[expose] public section


set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos708.FloorKernels.Block
open Erdos708.Slim

def den : ℕ := 10000

def hb (n : ℕ) := nsum (fun i => S/(i+1)) n

def lval (a b : ℕ) : ℤ := (binaryLo a:ℤ) - binaryHi b
def hval (a b : ℕ) : ℤ := (binaryHi a:ℤ) - binaryLo b

def ends (j : ℕ) (f : ℤ → ℤ) := decide (f j ≤ 0) && decide (f (j+1:ℕ) ≤ 0)

def ep (j : ℕ) :=
  let a := -A Eplus j-1000000
  let b := -B Eplus j
  ends j (fun i => C*i*i+2*a*i+b)
def em (j : ℕ) :=
  let a := A Eminus j-12000000000
  let b := B Eminus j
  let z : ℤ := ZEminus[j]?.getD 0
  ends j (fun i => ((den:ℤ)^2)*(2*a*i+b)+4*C*z*(z-i*den))
def pp (j : ℕ) :=
  let a := -A Pplus j-1000000
  let b := -B Pplus j
  ends j (fun i => 2*(a+C)*i+b)
def pm (j : ℕ) :=
  let a := A Pminus j-1000000
  let b := B Pminus j
  ends j (fun i => 2*(a-C)*i+b)
def fm (j : ℕ) :=
  let a := A Fminus j-1000000
  let b := B Fminus j
  let m : ℤ := hb (j/2)
  let f (i : ℕ) := decide ((S:ℤ)*(2*a*i+b)+C*i*i*(hval i 2-m) ≤ 0)
  f j && f (j+1)
def fp (j : ℕ) :=
  let a := -A Fplus j-8650000000
  let b := -B Fplus j
  let z := ZFplus[j]?.getD 0
  let m : ℤ := (hb (j/2) : ℤ)+(j/2:ℕ)-lval z den
  decide (j*den≤2*z) && decide (2*z≤(j+1)*den) &&
  ends j (fun i => (S:ℤ)*((den:ℤ)^2*(2*a*i+b)+4*C*z*z-2*C*z*i*den)+4*C*z*(i*den-z)*m)

def check6 (j : ℕ) := ep j && em j && pp j && pm j && fm j && fp j


end Erdos708.FloorKernels.Block
