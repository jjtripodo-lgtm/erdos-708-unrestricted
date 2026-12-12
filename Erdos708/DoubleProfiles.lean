module
public import Erdos708.DoubleCells

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner


open scoped Classical

/-- Two largest distinct bases, in either order. -/
structure Problem where
  R : Finset ℕ
  own : ℕ × Bool → ℕ
  clr : ℕ → Bool
  pos : ∀ a ∈ R, 0 < a
  member : ∀ i ∈ twin R, own i ∈ i.1.primeFactors
  diff : ∀ a ∈ R, own (a,false) ≠ own (a,true)
  small : ∀ i ∈ twin R, ∀ p ∈ i.1.primeFactors \ {own (i.1,false),own (i.1,true)}, p < own i

namespace Problem
variable (P : Problem)

def left (a : ℕ) := a.primeFactors \ {P.own (a,false),P.own (a,true)}

def ty (i : ℕ × Bool) := (P.own i,i.1.factorization (P.own i))

def layer (i : ℕ × Bool) (p : ℕ) :=
  if p ∈ P.left i.1 ∧ P.clr p = i.2 then i.1.factorization p else 0

def full (a : ℕ) : Set (ℕ × ℕ) :=
  {u | u.1.Prime ∧ ∃ s ∈ P.left a, u.1 ≤ s}

def mono (c : Bool) (a : ℕ) : Set (ℕ × ℕ) :=
  {u | u.1.Prime ∧ P.clr u.1 = c ∧ ∃ s ∈ P.left a, P.clr s = c ∧
    (u.1 < s ∨ (u.1 = s ∧ u.2 ≤ a.factorization s))}

def agrees (S : Set (ℕ × ℕ)) (a : ℕ) (x : ℤ) :=
  ∀ p j, (p,j) ∈ S → (Layout.powHit x p j ↔ p^j ∣ a)

def desc (S : ℕ → Set (ℕ × ℕ)) (a b : ℕ) :=
  S a ⊆ S b ∧ agrees (S a) a b

theorem self_agrees (S : Set (ℕ × ℕ)) (a : ℕ) : agrees S a a :=
  fun _ _ _ ↦ Int.natCast_dvd_natCast

theorem touch {S T : Set (ℕ × ℕ)} {a b : ℕ} {x : ℤ}
    (h : S ⊆ T) (ha : agrees S a x) (hb : agrees T b x) :
    agrees S a b :=
  fun p j hj ↦ (self_agrees S b p j hj).trans ((hb p j (h hj)).symm.trans (ha p j hj))

theorem full_chain (a b : ℕ) : P.full a ⊆ P.full b ∨ P.full b ⊆ P.full a := by
  by_cases h : P.full a ⊆ P.full b
  · exact Or.inl h
  obtain ⟨u,hu,hb⟩ := Set.not_subset.mp h
  obtain ⟨hp,s,hs,hq⟩ := hu
  right
  rintro v ⟨hv,t,ht,hl⟩
  have : t < u.1 := lt_of_not_ge (fun he ↦ hb ⟨hp,t,ht,he⟩)
  exact ⟨hv,s,hs,hl.trans (this.le.trans hq)⟩

theorem mono_chain (c : Bool) (a b : ℕ) :
    P.mono c a ⊆ P.mono c b ∨ P.mono c b ⊆ P.mono c a := by
  by_cases h : P.mono c a ⊆ P.mono c b
  · exact Or.inl h
  obtain ⟨u,hu,hb⟩ := Set.not_subset.mp h
  obtain ⟨hp,hc,s,hs,hcs,hq⟩ := hu
  right
  rintro v ⟨hv,hcv,t,ht,hct,hl⟩
  have hn : ¬ (u.1 < t ∨ (u.1 = t ∧ u.2 ≤ b.factorization t)) :=
    fun he ↦ hb ⟨hp,hc,t,ht,hct,he⟩
  refine ⟨hv,hcv,s,hs,hcs,?_⟩
  omega

theorem base_prime {a p : ℕ} (hp : p ∈ P.left a) : p.Prime :=
  (Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1).1

theorem own_prime {i : ℕ × Bool} (hi : i ∈ twin P.R) : (P.own i).Prime :=
  (Nat.mem_primeFactors.mp (P.member i hi)).1


end Problem
end Erdos708.Double

