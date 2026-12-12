module
public import Erdos708.BlockCohort

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner

open scoped Classical
namespace Problem
variable (P : Problem)


noncomputable def fromRows (clr : ℕ → Bool) (c : Bool) (t p N : ℕ) :=
  (Icc 1 N).filter (fun n : ℕ ↦
    (∀ q : ℕ, q.Prime → clr q = c → q < t → ¬ q ∣ n) ∧ ¬ p ∣ n ∧
      ∃ r : ℕ, r.Prime ∧ t < r ∧ r ∣ n)

noncomputable def toSlots (clr : ℕ → Bool) (c : Bool) (t p N : ℕ) (z : ℤ) :=
  (Ico z (z+(N:ℤ))).filter (fun x : ℤ ↦
    (∀ q : ℕ, q.Prime → clr q = c → q < t → ¬ (q:ℤ) ∣ x) ∧ ¬ (p:ℤ) ∣ x)

def ColorComparison (clr : ℕ → Bool) :=
  ∀ (c : Bool) (t p N : ℕ) (z : ℤ),
    (t = 1 ∨ (t.Prime ∧ clr t = c)) → t < p → p.Prime →
    (fromRows clr c t p N).card ≤ (toSlots clr c t p N z).card

variable {P} {c : Bool} {i : ℕ × Bool} {t p q j a W : ℕ}

theorem Source.divides (s : P.Source c i t a) (e : P.Edge c i t) : P.strip c i t ∣ a := by
  have ha := P.pos _ s.row
  apply blocks_dvd e.pos ha
  intro q hq ht
  have hd := (hq.pow_dvd_iff_le_factorization e.pos.ne').mpr
    (le_rfl : i.1.factorization q ≤ i.1.factorization q)
  rcases ht with he|⟨hc,hl⟩
  · subst q
    exact (exact_depth ha e.valid s.exactOwner _).mpr hd
  have hm := e.scope (j := i.1.factorization q) hq hc
    (hl.lt_or_eq.imp_right (fun h ↦ ⟨h,le_rfl⟩))
  exact Int.natCast_dvd_natCast.mp ((s.tests _ _ hm).mpr hd)

theorem Source.send (s : P.Source c i t a) (e : P.Edge c i t) (hw : a ≤ W) :
    a / P.strip c i t ∈ fromRows P.clr c t (P.own i) (W / P.strip c i t) := by
  have hd := s.divides e
  have ha := P.pos _ s.row
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) e.strip_pos,
    Nat.div_le_div_right hw⟩,?_,?_,?_⟩
  · intro q hq hc hl
    apply quotient_rough ha hd hq
    intro j hj
    exact (e.eval (j := j) hq (Or.inr ⟨hc,hl.le⟩)).mpr
      ((s.tests q j (e.scope hq hc (Or.inl hl))).mp (Int.natCast_dvd_natCast.mpr hj))
  · have hp := P.own_prime e.valid
    apply quotient_rough ha hd hp
    intro j hj
    exact (e.eval (j := j) hp (Or.inl rfl)).mpr ((exact_depth ha e.valid s.exactOwner j).mp hj)
  obtain ⟨r,hr,hl,he,hm⟩ := s.extra
  refine ⟨r,hr,hl,quotient_keeps hd hr ?_ hm ha⟩
  have hn : ¬ P.tag c i t r := fun h ↦ h.elim he (fun h ↦ hl.not_ge h.2)
  rw [strip,blocks_eval,ite_eq_right hn]

theorem Edge.send (e : P.Edge c i t) (hW : ∀ a ∈ P.R, a ≤ W) :
    (P.cohort c i).card ≤ (fromRows P.clr c t (P.own i) (W / P.strip c i t)).card := by
  apply card_le_card_of_injOn (fun a ↦ a / P.strip c i t)
  · intro a ha
    have s := e.source (mem_coe.mp ha)
    exact s.send e (hW a s.row)
  intro a ha b hb he
  exact quotient_inj ((e.source (mem_coe.mp ha)).divides e)
    ((e.source (mem_coe.mp hb)).divides e) he


end Problem
end Erdos708.Double

