module
public import Erdos708.DoubleProfiles

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner

open scoped Classical
namespace Problem
variable (P : Problem)


def depth (t : ℕ × ℕ) (x : ℤ) :=
  Layout.powHit x t.1 t.2 ∧ ¬ Layout.powHit x t.1 (t.2+1)

theorem depth_eq {t t' : ℕ × ℕ} {x : ℤ}
    (h : depth t x) (h' : depth t' x) (he : t.1 = t'.1) : t = t' := by
  apply Prod.ext he
  rcases lt_trichotomy t.2 t'.2 with hl|hl|hl
  · exact False.elim (h.2 ((Int.natCast_dvd_natCast.mpr
      (pow_dvd_pow t.1 hl)).trans (by rw [he]; exact h'.1)))
  · exact hl
  · exact False.elim (h'.2 ((Int.natCast_dvd_natCast.mpr
      (pow_dvd_pow t'.1 hl)).trans (by rw [← he]; exact h.1)))

noncomputable def reserve (U : Finset ℤ) (a : ℕ) :=
  U.filter (agrees (P.full a) a)

noncomputable def raw (U : Finset ℤ) (c : Bool) (i : ℕ × Bool) :=
  U.filter (fun x ↦ depth (P.ty i) x ∧ agrees (P.mono c i.1) i.1 x)

def genuine (c : Bool) (i j : ℕ × Bool) :=
  P.ty i = P.ty j ∧ desc (P.mono c) i.1 j.1

def blocker (c : Bool) (i : ℕ × Bool) (a : ℕ) :=
  P.own i ∈ P.left a ∧ depth (P.ty i) a ∧ agrees (P.mono c i.1) i.1 a

/-- Arithmetic hypotheses, solely counts on the original source rows
and the signed target. No unknown matching or slot assignment occurs. -/
def FullQuota (U : Finset ℤ) :=
  ∀ a ∈ P.R, (P.R.filter (desc P.full a)).card ≤ (P.reserve U a).card

def OwnerQuota (U : Finset ℤ) :=
  ∀ c i, i ∈ twin P.R →
    ((twin P.R).filter (P.genuine c i)).card + (P.R.filter (P.blocker c i)).card ≤
      (P.raw U c i).card

def Reserved (U : Finset ℤ) (f : ℕ → ℤ) :=
  Set.InjOn f P.R ∧ ∀ a ∈ P.R, f a ∈ P.reserve U a

variable {P} {U : Finset ℤ} {f : ℕ → ℤ}

theorem FullQuota.realize (h : P.FullQuota U) : ∃ f, P.Reserved U f := by
  refine cells P.R P.full (P.reserve U) (desc P.full)
    (fun i _ j _ ↦ P.full_chain i j) ?_ (fun i _ ↦ ⟨Set.Subset.rfl,self_agrees _ i⟩) h
  intro i _ j _ he x hx hy
  exact ⟨he,touch he (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩

theorem Reserved.lift (h : P.Reserved U f) {i : ℕ × Bool} (hi : i ∈ twin P.R)
    {a : ℕ} (ha : a ∈ P.R) (hp : P.own i ∈ P.left a) {c : Bool}
    (hx : f a ∈ P.raw U c i) : P.blocker c i a := by
  have hf : agrees (P.full a) a (f a) := (mem_filter.mp (h.2 _ ha)).2
  have he : ∀ j, Layout.powHit (a:ℤ) (P.own i) j ↔ Layout.powHit (f a) (P.own i) j :=
    fun j ↦ Int.natCast_dvd_natCast.trans
      (hf _ j ⟨P.own_prime hi,_,hp,le_rfl⟩).symm
  obtain ⟨_,⟨hg,hn⟩,hm⟩ := mem_filter.mp hx
  refine ⟨hp,⟨(he _).mpr hg,fun hhit ↦ hn ((he _).mp hhit)⟩,touch ?_ hm hf⟩
  rintro u ⟨hq,_,s,hs,_,hl⟩
  have := P.small _ hi s hs
  exact ⟨hq,_,hp,by omega⟩


end Problem
end Erdos708.Double

