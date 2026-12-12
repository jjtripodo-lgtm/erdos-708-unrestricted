module
public import Erdos708.DoubleQuota

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem

/-- The product of the complete primary parts selected by a test. -/
noncomputable def blocks (a : ℕ) (T : ℕ → Prop) : ℕ :=
  (a.factorization.filter T).prod (· ^ ·)

variable {a b d p q : ℕ} {T : ℕ → Prop}

theorem blocks_le (a : ℕ) (T : ℕ → Prop) :
    a.factorization.filter T ≤ a.factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split <;> simp

theorem blocks_eval (a : ℕ) (T : ℕ → Prop) (p : ℕ) :
    (blocks a T).factorization p = if T p then a.factorization p else 0 := by
  unfold blocks
  rw [Nat.factorization_prod_pow_eq_self_of_le_factorization (blocks_le a T),
    Finsupp.filter_apply]

theorem blocks_pos (ha : 0 < a) (T : ℕ → Prop) : 0 < blocks a T :=
  Nat.pos_of_dvd_of_pos (Nat.prod_pow_dvd_of_le_factorization (blocks_le a T)) ha

theorem blocks_dvd (ha : 0 < a) (hb : 0 < b) (T : ℕ → Prop)
    (hd : ∀ p : ℕ, p.Prime → T p → p ^ (a.factorization p) ∣ b) :
    blocks a T ∣ b := by
  apply (Nat.factorization_prime_le_iff_dvd (blocks_pos ha T).ne' hb.ne').mp
  intro p hp
  rw [blocks_eval]
  split
  · rename_i ht
    exact (hp.pow_dvd_iff_le_factorization hb.ne').mp (hd p hp ht)
  · exact Nat.zero_le _

/-- Complete extraction leaves a rough cofactor at every exact test. -/
theorem quotient_rough (hb : 0 < b) (hd : d ∣ b) (hp : p.Prime)
    (he : ∀ j : ℕ, p^j ∣ b → p^j ∣ d) : ¬p ∣ b / d := by
  intro hq
  have hpos := Nat.pos_of_dvd_of_pos hd hb
  have hle := (hp.pow_dvd_iff_le_factorization hpos.ne').mp
    (he _ ((hp.pow_dvd_iff_le_factorization hb.ne').mpr le_rfl))
  have hf := hp.factorization_pos_of_dvd
    (Nat.div_pos (Nat.le_of_dvd hb hd) hpos).ne' hq
  rw [Nat.factorization_div hd, Finsupp.tsub_apply] at hf
  omega

theorem quotient_keeps (hd : d ∣ b) (hp : p.Prime)
    (h0 : d.factorization p = 0) (hb : p ∣ b) (hb' : 0 < b) :
    p ∣ b / d := by
  have hpos := Nat.pos_of_dvd_of_pos hd hb'
  apply (hp.dvd_iff_one_le_factorization
    (Nat.div_pos (Nat.le_of_dvd hb' hd) hpos).ne').mpr
  rw [Nat.factorization_div hd, Finsupp.tsub_apply, h0, Nat.sub_zero]
  exact hp.factorization_pos_of_dvd hb'.ne' hb

theorem quotient_lift {x : ℤ} (hd : 0 < d) (hp : p.Prime)
    (hx : ¬(p : ℤ) ∣ x) (j : ℕ) :
    Layout.powHit (x * d) p j ↔ p^j ∣ d := by
  have hn : x.natAbs ≠ 0 := fun h ↦ hx (Int.natCast_dvd.mpr (h.symm ▸ dvd_zero _))
  have h0 := Nat.factorization_eq_zero_of_not_dvd (n := x.natAbs)
    (p := p) (fun h ↦ hx (Int.natCast_dvd.mpr h))
  unfold Layout.powHit
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast,
    hp.pow_dvd_iff_le_factorization (mul_ne_zero hn hd.ne'),
    hp.pow_dvd_iff_le_factorization hd.ne', Nat.factorization_mul hn hd.ne',
    Finsupp.add_apply, h0, zero_add]

theorem quotient_inj {x y : ℕ} (hx : d ∣ x) (hy : d ∣ y)
    (he : x / d = y / d) : x = y :=
  (Nat.div_mul_cancel hx).symm.trans ((congrArg (· * d) he).trans (Nat.div_mul_cancel hy))

/-- The signed quotient spine, in the order used in quotient_lift. -/
theorem quotient_spine (z : ℤ) (W d : ℕ) (hd : 0 < d) :
    ∃ t : ℤ, ∀ x ∈ signedSites t (W/d), x * d ∈ signedSites z W := by
  have hd' : (0:ℤ) < d := by omega
  let t := (z-1)/(d:ℤ)
  have hlo : z-1 < (t+1)*d := Int.lt_ediv_add_one_mul_self _ hd'
  have hhi : t*d ≤ z-1 := Int.ediv_mul_le _ hd'.ne'
  have hw : ((W/d:ℕ):ℤ)*d ≤ W := by
    rw [← Nat.cast_mul]; exact Int.ofNat_le.mpr (Nat.div_mul_le_self W d)
  refine ⟨t+1,fun x hx ↦ ?_⟩
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have hl' := Int.mul_le_mul_of_nonneg_right hl hd'.le
  have hu' := Int.mul_le_mul_of_nonneg_right (show x ≤ t+(W/d:ℕ) by omega) hd'.le
  rw [add_mul] at hu'
  exact mem_Ico.mpr ⟨by omega, by omega⟩


end Problem
end Erdos708.Double
