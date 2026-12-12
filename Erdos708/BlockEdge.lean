module
public import Erdos708.RoughBase

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner

open scoped Classical
namespace Problem
variable (P : Problem)


structure Edge (c : Bool) (i : ℕ × Bool) (t : ℕ) : Prop where
  valid : i ∈ twin P.R
  terminal : t = 1 ∨ t ∈ P.left i.1 ∧ P.clr t = c
  largest : ∀ q ∈ P.left i.1, P.clr q = c → q ≤ t

def tag (c : Bool) (i : ℕ × Bool) (t q : ℕ) :=
  q = P.own i ∨ (P.clr q = c ∧ q ≤ t)

noncomputable def strip (c : Bool) (i : ℕ × Bool) (t : ℕ) :=
  blocks i.1 (P.tag c i t)

variable {P} {c : Bool} {i : ℕ × Bool} {t p q j : ℕ}

theorem terminal_exists (hi : i ∈ twin P.R) (c : Bool) : ∃ t, P.Edge c i t := by
  let S := (P.left i.1).filter (fun q ↦ P.clr q = c)
  rcases S.eq_empty_or_nonempty with h|h
  · refine ⟨1,hi,Or.inl rfl,?_⟩
    intro q hq hc
    have : q ∈ S := mem_filter.mpr ⟨hq,hc⟩
    simp [h] at this
  exact ⟨S.max' h,hi,Or.inr (mem_filter.mp (S.max'_mem h)),
    fun q hq hc ↦ le_max' S q (mem_filter.mpr ⟨hq,hc⟩)⟩

theorem Edge.spec (e : P.Edge c i t) : t = 1 ∨ (t.Prime ∧ P.clr t = c) :=
  e.terminal.imp_right (fun h ↦ ⟨P.base_prime h.1,h.2⟩)

theorem Edge.bound (e : P.Edge c i t) : t < P.own i := by
  rcases e.terminal with h|h
  · rw [h]
    exact (P.own_prime e.valid).one_lt
  exact P.small i e.valid t h.1

theorem Edge.pos (e : P.Edge c i t) : 0 < i.1 :=
  P.pos _ (mem_twin.mp e.valid)

theorem Edge.strip_pos (e : P.Edge c i t) : 0 < P.strip c i t :=
  blocks_pos e.pos _

theorem Edge.scope (e : P.Edge c i t) (hq : q.Prime) (hc : P.clr q = c)
    (hl : q < t ∨ q = t ∧ j ≤ i.1.factorization q) :
    (q,j) ∈ P.mono c i.1 := by
  rcases e.terminal with h|h
  · have := hq.one_lt
    omega
  refine ⟨hq,hc,t,h.1,h.2,?_⟩
  rcases hl with hl|⟨rfl,hl⟩
  · exact Or.inl hl
  · exact Or.inr ⟨rfl,hl⟩

theorem Edge.eval (e : P.Edge c i t) (hq : q.Prime) (ht : P.tag c i t q) :
    q^j ∣ P.strip c i t ↔ q^j ∣ i.1 := by
  rw [hq.pow_dvd_iff_le_factorization e.strip_pos.ne',
    hq.pow_dvd_iff_le_factorization e.pos.ne',strip,blocks_eval,ite_eq_left ht]

theorem own_depth (hi : i ∈ twin P.R) : depth (P.ty i) i.1 := by
  have hp := P.own_prime hi
  have hm := P.pos _ (mem_twin.mp hi)
  unfold depth Layout.powHit ty
  simp only [Int.natCast_dvd_natCast,hp.pow_dvd_iff_le_factorization hm.ne']
  omega

theorem exact_depth {a : ℕ} (ha : 0 < a) (hi : i ∈ twin P.R)
    (h : depth (P.ty i) a) (j : ℕ) : P.own i ^ j ∣ a ↔ P.own i ^ j ∣ i.1 := by
  have hp := P.own_prime hi
  have hm := P.pos _ (mem_twin.mp hi)
  unfold depth Layout.powHit ty at h
  simp only [Int.natCast_dvd_natCast,hp.pow_dvd_iff_le_factorization ha.ne'] at h
  rw [hp.pow_dvd_iff_le_factorization ha.ne',hp.pow_dvd_iff_le_factorization hm.ne']
  omega


end Problem
end Erdos708.Double

