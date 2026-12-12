module
public import Erdos708.DoubleQuota

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double.PDisc
open Finset
open scoped Classical
noncomputable section

def Paired (clr : ℕ → Bool) : Prop := ∀ r s : ℕ, r.Prime → s.Prime → r<s → clr r=clr s → ∃ b : ℕ, b.Prime ∧ r<b ∧ b<s ∧ clr b ≠ clr s

variable (clr : ℕ → Bool) (c : Bool)
def av (s n : ℕ) := ∀ q : ℕ, q.Prime → clr q = c → q ≤ s → ¬ q ∣ n
def az (s : ℕ) (x : ℤ) := ∀ q : ℕ, q.Prime → clr q = c → q ≤ s → ¬ (q:ℤ) ∣ x
def src (s N : ℕ) := (Icc 1 N).filter (av clr c s)
def tgt (s : ℕ) (z : ℤ) (N : ℕ) := (Ico z (z+(N:ℤ))).filter (az clr c s)
def tiny (s n : ℕ) := ∀ q : ℕ, q.Prime → q ∣ n → q ≤ s
def sm (s N : ℕ) := (src clr c s N).filter (tiny s)
def A (s p N : ℕ) := (src clr c s N).filter fun n => ¬ p ∣ n
def B (s p : ℕ) (z : ℤ) (N : ℕ) := (tgt clr c s z N).filter fun x => ¬ (p:ℤ) ∣ x

end
end Erdos708.Double.PDisc
