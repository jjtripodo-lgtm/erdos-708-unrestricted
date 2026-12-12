module
public import Erdos708.DoubleSlots

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner

open scoped Classical
namespace Problem
variable (P : Problem)


def layout (f : ℕ → ℤ) (π : ℕ × Bool → ℕ × Bool)
    (g : ℕ × Bool → ℤ × ℕ) : Layout (ℕ × Bool) where
  I := twin P.R
  color := Prod.snd
  baseColor := P.clr
  owner := fun i ↦ (P.ty (π i)).1
  height := fun i ↦ (P.ty (π i)).2
  layer := P.layer
  site := fun i ↦ (g i).1
  backup := fun i ↦ f i.1

variable {P} {U : Finset ℤ} {f : ℕ → ℤ} {π : ℕ × Bool → ℕ × Bool}
  {g : ℕ × Bool → ℤ × ℕ}

theorem layer_spec {i : ℕ × Bool} {p : ℕ} (h : 0 < P.layer i p) :
    p ∈ P.left i.1 ∧ P.clr p = i.2 ∧ P.layer i p = i.1.factorization p := by
  unfold layer at *
  split at h
  · rename_i hm
    exact ⟨hm.1,hm.2,ite_eq_left hm⟩
  · omega

theorem Reserved.charge (h : P.Reserved U f)
    (hgood : ∀ i ∈ twin P.R, ∃ b : Bool,
      P.ty (π i) = P.ty (i.1,b) ∧ g i ∈ P.slots U f i.2 (i.1,b)) :
    ∀ i ∈ twin P.R, ∀ p, 0 < P.layer i p → P.clr p = i.2 ∧ p < (P.ty (π i)).1 ∧
      Layout.powHit (g i).1 p (P.layer i p) ∧ Layout.powHit (f i.1) p (P.layer i p) := by
  intro i hi p hp
  obtain ⟨b,he,hm⟩ := hgood i hi
  obtain ⟨hl,hc,hd⟩ := layer_spec (P := P) (i := i) (p := p) hp
  have ha := mem_twin.mp (show i ∈ twin P.R from hi)
  have hprime := P.base_prime hl
  have hdiv : p ^ (P.layer i p) ∣ i.1 :=
    (hprime.pow_dvd_iff_le_factorization (P.pos _ ha).ne').mpr hd.le
  refine ⟨hc,?_,?_,?_⟩
  · rw [he]
    exact P.small (i.1,b) (mem_twin.mpr ha) p hl
  · have hx := (mem_filter.mp (mem_sdiff.mp (P.mem_slots.mp hm).1).1).2.2
    exact (hx p (P.layer i p) ⟨hprime,hc,p,hl,hc,Or.inr ⟨rfl,hd.le⟩⟩).mpr hdiv
  · have hx := (mem_filter.mp (h.2 _ ha)).2
    exact (hx p (P.layer i p) ⟨hprime,p,hl,le_rfl⟩).mpr hdiv

theorem Reserved.no_risk (h : P.Reserved U f)
    (hgood : ∀ i ∈ twin P.R, ∃ b : Bool,
      P.ty (π i) = P.ty (i.1,b) ∧ g i ∈ P.slots U f i.2 (i.1,b)) :
    ∀ i ∈ (P.layout f π g).I, ¬ (P.layout f π g).risk i := by
  intro i hi hr
  obtain ⟨j,hj,heq,hpos⟩ := hr
  obtain ⟨b,he,hm⟩ := hgood i hi
  have hx := (P.mem_slots.mp hm).1
  change f j.1 = (g i).1 at heq
  rw [← heq] at hx
  have hl := (layer_spec (P := P) (i := j) (p := (P.ty (π i)).1) hpos).1
  rw [he] at hl
  exact h.protect (i := (i.1,b)) (a := j.1) (c := i.2) (mem_twin.mpr ((mem_twin (i := i)).mp hi)) (mem_twin.mp hj) hx hl

theorem Reserved.ready (h : P.Reserved U f) (hg : Set.InjOn g (twin P.R))
    (hgood : ∀ i ∈ twin P.R, ∃ b : Bool,
      P.ty (π i) = P.ty (i.1,b) ∧ g i ∈ P.slots U f i.2 (i.1,b)) :
    (P.layout f π g).Ready U ∧ (P.layout f π g).guarded := by
  have hin : ∀ i ∈ twin P.R, (P.ty (π i)).1 = (g i).2 := by
    intro i hi
    obtain ⟨b,he,hm⟩ := hgood i hi
    rw [he]
    exact (P.mem_slots.mp hm).2
  have v : (P.layout f π g).Ready U := by
    constructor
    · intro i hi
      obtain ⟨b,_,hm⟩ := hgood i hi
      exact (mem_filter.mp (mem_sdiff.mp (P.mem_slots.mp hm).1).1).1
    · intro i hi
      exact (mem_filter.mp (h.2 i.1 (mem_twin.mp hi))).1
    · intro i hi j hj he
      apply hg hi hj
      exact Prod.ext ((Prod.mk.inj he).1)
        ((hin i hi).symm.trans (((Prod.mk.inj he).2).trans (hin j hj)))
    · intro i hi j hj he
      exact Prod.ext (h.1 (mem_twin.mp hi) (mem_twin.mp hj) ((Prod.mk.inj he).1))
        ((Prod.mk.inj he).2)
    · intro i hi
      obtain ⟨b,he,hm⟩ := hgood i hi
      change Layout.powHit (g i).1 (P.ty (π i)).1 (P.ty (π i)).2
      rw [he]
      exact (mem_filter.mp (mem_sdiff.mp (P.mem_slots.mp hm).1).1).2.1.1
    · exact h.charge hgood
  exact ⟨v,Layout.no_risk v (h.no_risk hgood)⟩

theorem build (h : P.FullQuota U) (ho : P.OwnerQuota U) :
    ∃ f π g, (twin P.R).image π = twin P.R ∧
      (P.layout f π g).Ready U ∧ (P.layout f π g).guarded := by
  obtain ⟨f,hf⟩ := h.realize
  choose slot hi hm using ho.matching f
  obtain ⟨π,b,_,hπ,ht,hg⟩ := transport P.R P.ty slot hi (by
    intro i h1 j h2 he
    have hh := hm true i h1
    rw [he] at hh
    exact type_eq hh (hm false j h2))
  exact ⟨f,π,_,hπ,hf.ready hg (fun i hi ↦
    ⟨b i,ht i hi,hm i.2 (i.1,b i) (mem_twin.mpr ((mem_twin (i := i)).mp hi))⟩)⟩


end Problem
end Erdos708.Double

