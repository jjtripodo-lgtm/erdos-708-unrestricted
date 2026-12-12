module
public import Init

@[expose] public section

/-!
Finite arithmetic for the exact two-block sieve.
No analytic lemma is asserted here. All scales are integers.
-/
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos708.Slim
def S : Nat := 10000000000000000
def up (a b : Nat) : Nat := (a+b-1)/b
def ball (p : Nat → Bool) : Nat → Bool
| 0 => true
| n+1 => p n && ball p n
def span (a b : Nat) (p : Nat → Bool) : Bool := ball (fun i => p (a+i)) (b-a)
def nsum (p : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => nsum p n + p n
def logTerm (v : Nat) : Nat → Nat
| 0 => v
| n+1 => logTerm v n * v * v / (S*S)
def lowLog (x y : Nat) : Nat :=
  let v := (x-y)*S/(x+y)
  nsum (fun i => 2*logTerm v i/(2*i+1)) 20
def lg (x : Nat) : Nat :=
  nsum (fun i => if 2^(i+1) ≤ x then 1 else 0) 9
def loLog (x : Nat) := lowLog x (2^(lg x)) + lg x * lowLog 2 1
def hiLog (x : Nat) := loLog x + 10000*(lg x+1)
def prime600 (x : Nat) : Bool :=
  decide (2 ≤ x ∧ x ≤ 600) && span 2 25 (fun j => decide (x ≤ j ∨ x % j ≠ 0))
def oddPrimes : List Nat :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,
   193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,
   293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,
   409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,
   521,523,541,547,557,563,569,571,577,587,593,599]
def fac : Nat → Nat
| 0 => 1
| n+1 => fac n * (n+1)
def harm := nsum (fun i => S/(i+1)) 1000
def eLo := harm - hiLog 1000 - S / 2000
def eHi := harm + 1000 - loLog 1000 - S / 2000 + S / 1000000
def tayNum (x : Nat) :=
  nsum (fun i => x^i * S^(19-i) * (fac 20 / fac i)) 20
def kl := 5614589688958881
def kh := 5614595303608086
def basic : Bool :=
  decide (oddPrimes = ((List.range 601).drop 3).filter prime600) &&
  decide (oddPrimes.length = 108) &&
  span 1 1001 (fun x => decide (2^(lg x) ≤ x ∧ x ≤ 2*2^(lg x))) &&
  decide (loLog 600 * 100 > 639*S) &&
  decide (0 < eLo ∧ eLo < eHi ∧ eHi < S) &&
  decide (S^20*fac 20/(tayNum eHi+2*S^19) = kl) &&
  decide (up (S^20*fac 20) (tayNum eLo) = kh) &&
  decide (56*S < 100*kl ∧ kl < kh ∧ 100*kh < 57*S) &&
  decide (100000 * nsum (fun i => 4^(8-i)*(fac 8 / fac i)) 9 > 128402 * 4^8 * fac 8)
theorem basic_pass : basic = true := by decide +kernel
end Erdos708.Slim
