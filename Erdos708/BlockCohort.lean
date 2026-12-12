module
public import Erdos708.BlockEdge

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner

open scoped Classical
namespace Problem
variable (P : Problem)


/-- Genuine incidences are counted as sources, not as freely
repeatable labels. At fixed owner type the projection is injective,
and its image is disjoint from the obstructing source rows. -/
noncomputable def cohort (c : Bool) (i : ℕ × Bool) :=
  ((twin P.R).filter (P.genuine c i)).image Prod.fst ∪ P.R.filter (P.blocker c i)

structure Source (c : Bool) (i : ℕ × Bool) (t a : ℕ) : Prop where
  row : a ∈ P.R
  exactOwner : depth (P.ty i) a
  tests : agrees (P.mono c i.1) i.1 a
  extra : ∃ r : ℕ, r.Prime ∧ t < r ∧ r ≠ P.own i ∧ r ∣ a

variable {P} {c : Bool} {i k : ℕ × Bool} {t p q j a : ℕ}

theorem own_not_left (P : Problem) (i : ℕ × Bool) : P.own i ∉ P.left i.1 := by
  rintro h
  apply (mem_sdiff.mp h).2
  rcases i with ⟨a,_|_⟩ <;> simp

theorem other_owner (P : Problem) (hk : k ∈ twin P.R) :
    P.own (k.1,!k.2) ≠ P.own k := by
  rcases k with ⟨a,_|_⟩
  · exact (P.diff _ (mem_twin.mp hk)).symm
  · exact P.diff _ (mem_twin.mp hk)

theorem cohort_card (P : Problem) (c : Bool) (i : ℕ × Bool) :
    (P.cohort c i).card =
    ((twin P.R).filter (P.genuine c i)).card + (P.R.filter (P.blocker c i)).card := by
  have hd : Disjoint (((twin P.R).filter (P.genuine c i)).image Prod.fst)
      (P.R.filter (P.blocker c i)) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have he : P.own i = P.own k := congrArg Prod.fst (mem_filter.mp hk).2.1
    have hl := (mem_filter.mp hb).2.1
    rw [he] at hl
    exact P.own_not_left _ hl
  have hi : Set.InjOn (Prod.fst : ℕ × Bool → ℕ) ((twin P.R).filter (P.genuine c i)) := by
    rintro ⟨a,b⟩ h1 ⟨a',b'⟩ h2 he
    change a = a' at he
    subst a'
    obtain ⟨hr,ht,_⟩ := mem_filter.mp (mem_coe.mp h1)
    have h : P.own (a,b) = P.own (a,b') :=
      congrArg Prod.fst (ht.symm.trans (mem_filter.mp (mem_coe.mp h2)).2.1)
    have hn := P.diff _ (mem_twin.mp hr)
    cases b <;> cases b' <;> first | rfl | exact False.elim (hn h) | exact False.elim (hn h.symm)
  rw [cohort,card_union_of_disjoint hd,card_image_of_injOn hi]

theorem Edge.extend (e : P.Edge c i t) (hk : k ∈ twin P.R)
    (h : P.genuine c i k) : P.Source c i t k.1 := by
  have hr := mem_twin.mp hk
  have ht : P.own i = P.own k := congrArg Prod.fst h.1
  let u := (k.1,!k.2)
  have hu : u ∈ twin P.R := mem_twin.mpr hr
  refine ⟨hr,?_,h.2.2, P.own u,P.own_prime hu,?_,?_,
    (Nat.mem_primeFactors.mp (P.member _ hu)).2.1⟩
  · rw [h.1]
    exact own_depth hk
  · rcases e.terminal with h1|⟨hl,hc⟩
    · rw [h1]
      exact (P.own_prime hu).one_lt
    have hm : (t,0) ∈ P.mono c i.1 := ⟨P.base_prime hl,hc,t,hl,hc,Or.inr ⟨rfl,Nat.zero_le _⟩⟩
    obtain ⟨_,_,s,hs,_,hls⟩ := h.2.1 hm
    have hle : t ≤ s := hls.elim (fun h ↦ h.le) (fun h ↦ h.1.le)
    exact lt_of_le_of_lt hle (P.small u hu s hs)
  · rw [ht]
    exact P.other_owner hk

theorem Edge.source (e : P.Edge c i t) (h : a ∈ P.cohort c i) : P.Source c i t a := by
  rcases mem_union.mp h with hg|hb
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
    exact e.extend (mem_filter.mp hk).1 (mem_filter.mp hk).2
  obtain ⟨ha,hl,he,hm⟩ := mem_filter.mp hb
  have hk : (a,false) ∈ twin P.R := mem_twin.mpr ha
  have hu := P.small (a,false) hk _ hl
  exact ⟨ha,he,hm,_,P.own_prime hk,e.bound.trans hu,hu.ne',
    (Nat.mem_primeFactors.mp (P.member _ hk)).2.1⟩


end Problem
end Erdos708.Double

