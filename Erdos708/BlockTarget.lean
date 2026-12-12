module
public import Erdos708.BlockSource

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner

open scoped Classical
namespace Problem
variable (P : Problem)


variable {P} {c : Bool} {i : ℕ × Bool} {t p q j a W : ℕ}

theorem Edge.take_depth (e : P.Edge c i t) {x : ℤ} (hx : ¬ (P.own i : ℤ) ∣ x) :
    depth (P.ty i) (x * P.strip c i t) := by
  have hp := P.own_prime e.valid
  have he (j : ℕ) : Layout.powHit (x * P.strip c i t) (P.own i) j ↔
      Layout.powHit i.1 (P.own i) j :=
    (quotient_lift e.strip_pos hp hx j).trans
      ((e.eval hp (Or.inl rfl)).trans Int.natCast_dvd_natCast.symm)
  have hh := own_depth e.valid
  exact ⟨(he _).mpr hh.1,fun h ↦ hh.2 ((he _).mp h)⟩

theorem Edge.take_tests (e : P.Edge c i t) {x : ℤ}
    (hx : ∀ q : ℕ, q.Prime → P.clr q = c → q < t → ¬ (q:ℤ) ∣ x) :
    agrees (P.mono c i.1) i.1 (x * P.strip c i t) := by
  rintro q j ⟨hq,hc,s,hs,hcs,hl⟩
  have hst := e.largest s hs hcs
  have hle : q ≤ t := (hl.elim (fun h ↦ h.le) (fun h ↦ h.1.le)).trans hst
  have hval := e.eval (j := j) hq (Or.inr ⟨hc,hle⟩)
  rcases hle.lt_or_eq with h|h
  · exact (quotient_lift e.strip_pos hq (hx q hq hc h) j).trans hval
  have he : q = s := by change q < s ∨ q = s ∧ j ≤ i.1.factorization s at hl; omega
  have hdiv : q^j ∣ i.1 := by
    apply (hq.pow_dvd_iff_le_factorization e.pos.ne').mpr
    subst s
    exact (hl.resolve_left (lt_irrefl q)).2
  exact ⟨fun _ ↦ hdiv,fun hd ↦ dvd_mul_of_dvd_right
    (Int.natCast_dvd_natCast.mpr (hval.mpr hd)) x⟩

theorem Edge.take (e : P.Edge c i t) (z : ℤ) (W : ℕ) :
    ∃ u, (toSlots P.clr c t (P.own i) (W / P.strip c i t) u).card ≤
      (P.raw (signedSites z W) c i).card := by
  obtain ⟨u,hu⟩ := quotient_spine z W _ e.strip_pos
  refine ⟨u,card_le_card_of_injOn (fun x : ℤ ↦ x * P.strip c i t) ?_ ?_⟩
  · intro x hx
    obtain ⟨hm,hr,hp⟩ := mem_filter.mp (mem_coe.mp hx)
    exact mem_filter.mpr ⟨hu _ hm,e.take_depth hp,e.take_tests hr⟩
  intro x _ y _ he
  exact mul_right_cancel₀ (show (P.strip c i t:ℤ) ≠ 0 from
    Int.natCast_ne_zero.mpr e.strip_pos.ne') he

theorem ownerQuota_of_color (h : ColorComparison P.clr)
    (hW : ∀ a ∈ P.R, a ≤ W) (z : ℤ) : P.OwnerQuota (signedSites z W) := by
  intro c i hi
  obtain ⟨t,e⟩ := terminal_exists hi c
  obtain ⟨u,hu⟩ := e.take z W
  rw [← cohort_card]
  exact (e.send hW).trans ((h c t (P.own i) _ u e.spec e.bound (P.own_prime hi)).trans hu)


end Problem
end Erdos708.Double

