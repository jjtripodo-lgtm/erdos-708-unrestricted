module
public import Erdos708.RoughBase

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem

/-- Positive sifted integers with at least two distinct surviving bases. -/
noncomputable def twoLarge (p N : ℕ) :=
  (Icc 1 N).filter (fun b ↦
    (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ b) ∧
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ p < r ∧ p < s ∧ r ≠ s ∧ r ∣ b ∧ s ∣ b)

/-- Signed survivors with the inclusive terminal test. -/
noncomputable def survivors (p N : ℕ) (z : ℤ) :=
  (signedSites z N).filter (fun x ↦ ∀ q : ℕ, q.Prime → q ≤ p → ¬ (q : ℤ) ∣ x)

/-- Analytic input only: every signed interval of the same length retains
at least as many rough integers as the positive interval retains with
at least two distinct large bases. -/
def RoughComparison : Prop :=
  ∀ p : ℕ, p.Prime → ∀ N : ℕ, p^2 < N →
    ∀ z : ℤ, (twoLarge p N).card ≤ (survivors p N z).card

variable {P : Problem} {a b p q W : ℕ}

theorem twoLarge_width (h : b ∈ twoLarge p W) : p^2 < W := by
  obtain ⟨hv,_,r,s,hr,hs,hl,hu,he,hd,hd'⟩ := mem_filter.mp h
  obtain ⟨hb,hw⟩ := mem_Icc.mp hv
  have hmul := (Nat.coprime_primes hr hs).mpr he
  have hlow : p * p < r * s := Nat.mul_lt_mul_of_lt_of_lt hl hu
  rw [sq]
  exact hlow.trans_le ((Nat.le_of_dvd hb (hmul.mul_dvd_of_dvd_of_dvd hd hd')).trans hw)

theorem exact_of_agrees (ha : a ∈ P.R) (hb : b ∈ P.R)
    (hp : p ∈ P.left a) (h : desc P.full a b) (hq : q.Prime) (hl : q ≤ p) :
    b.factorization q = a.factorization q := by
  have hiff : ∀ j : ℕ, j ≤ b.factorization q ↔ j ≤ a.factorization q := by
    intro j
    rw [← hq.pow_dvd_iff_le_factorization (P.pos b hb).ne',
      ← hq.pow_dvd_iff_le_factorization (P.pos a ha).ne']
    exact Int.natCast_dvd_natCast.symm.trans (h.2 q j ⟨hq,p,hp,hl⟩)
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

theorem prefix_dvd (ha : a ∈ P.R) (hb : b ∈ P.R)
    (hp : p ∈ P.left a) (h : desc P.full a b) :
    blocks a (· ≤ p) ∣ b := by
  apply blocks_dvd (P.pos _ ha) (P.pos _ hb)
  intro q hq hl
  apply (hq.pow_dvd_iff_le_factorization (P.pos b hb).ne').mpr
  exact (exact_of_agrees ha hb hp h hq hl).symm.le

theorem source_quotient (hW : ∀ b ∈ P.R, b ≤ W)
    (ha : a ∈ P.R) (hb : b ∈ P.R) (hp : p ∈ P.left a) (h : desc P.full a b) :
    b / blocks a (· ≤ p) ∈ twoLarge p (W / blocks a (· ≤ p)) := by
  let d := blocks a (· ≤ p)
  have hd : d ∣ b := prefix_dvd ha hb hp h
  have hpos : 0 < d := blocks_pos (P.pos _ ha) _
  have hb' := P.pos _ hb
  have hbase := P.base_prime hp
  obtain ⟨_,s,hs,hps⟩ := h.1 (show (p,0) ∈ P.full a from ⟨hbase,p,hp,le_rfl⟩)
  have howner (c : Bool) : p < P.own (b,c) ∧ P.own (b,c) ∣ b / d := by
    have hi : (b,c) ∈ twin P.R := mem_twin.mpr hb
    have hl : p < P.own (b,c) := lt_of_le_of_lt hps (P.small (b,c) hi s hs)
    refine ⟨hl,quotient_keeps hd (P.own_prime hi) ?_
      (Nat.mem_primeFactors.mp (P.member _ hi)).2.1 hb'⟩
    exact (blocks_eval _ _ _).trans (ite_eq_right hl.not_ge)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb' hd) hpos,
    Nat.div_le_div_right (hW b hb)⟩,?_,P.own (b,false),P.own (b,true),
    P.own_prime (mem_twin.mpr hb),P.own_prime (mem_twin.mpr hb),
    (howner false).1,(howner true).1,P.diff _ hb,(howner false).2,(howner true).2⟩
  intro q hq hl
  apply quotient_rough hb' hd hq
  intro j hj
  apply (hq.pow_dvd_iff_le_factorization hpos.ne').mpr
  rw [show d = blocks a (· ≤ p) by rfl, blocks_eval, ite_eq_left hl,
    ← exact_of_agrees ha hb hp h hq hl]
  exact (hq.pow_dvd_iff_le_factorization hb'.ne').mp hj

theorem target_quotient (z : ℤ) (W : ℕ) (ha : a ∈ P.R)
    (hmax : ∀ q ∈ P.left a, q ≤ p) :
    ∃ t : ℤ, (survivors p (W / blocks a (· ≤ p)) t).card ≤
      (P.reserve (signedSites z W) a).card := by
  let d := blocks a (· ≤ p)
  have hd : 0 < d := blocks_pos (P.pos _ ha) _
  obtain ⟨t,ht⟩ := quotient_spine z W d hd
  refine ⟨t,card_le_card_of_injOn (fun x : ℤ ↦ x*d) ?_ ?_⟩
  · intro x hx
    obtain ⟨hx',hr⟩ := mem_filter.mp (mem_coe.mp hx)
    refine mem_filter.mpr ⟨ht _ hx',?_⟩
    rintro q j ⟨hq,s,hs,hl⟩
    have hl' : q ≤ p := le_trans hl (hmax _ hs)
    rw [quotient_lift hd hq (hr q hq hl'), hq.pow_dvd_iff_le_factorization hd.ne',
      hq.pow_dvd_iff_le_factorization (P.pos _ ha).ne', show d = blocks a (· ≤ p) by rfl,
      blocks_eval, ite_eq_left hl']
  · intro x _ y _ he
    exact mul_right_cancel₀ (show (d:ℤ) ≠ 0 by omega) he

/-- Reduction of the full-prefix quota to the one-dimensional comparison.
No condition is imposed on the signs of the target or the source ranks. -/
theorem fullQuota_of_rough (h : RoughComparison)
    (hW : ∀ b ∈ P.R, b ≤ W) (z : ℤ) : P.FullQuota (signedSites z W) := by
  intro a ha
  rcases (P.left a).eq_empty_or_nonempty with hn | hn
  · have hres : P.reserve (signedSites z W) a = signedSites z W := by
      apply filter_true_of_mem
      rintro x _ q j ⟨_,s,hs,_⟩
      simp [hn] at hs
    rw [hres]
    have hl : P.R.filter (desc P.full a) ⊆ Icc 1 W := by
      intro b hb
      have hb' := (mem_filter.mp hb).1
      exact mem_Icc.mpr ⟨P.pos _ hb', hW _ hb'⟩
    refine (card_le_card hl).trans ?_
    simp [signedSites,Int.card_Ico]
  let p := (P.left a).max' hn
  have hp : p ∈ P.left a := max'_mem _ _
  have hm : ∀ q ∈ P.left a, q ≤ p := fun q hq ↦ le_max' _ q hq
  let d := blocks a (· ≤ p)
  have hs : (P.R.filter (desc P.full a)).card ≤ (twoLarge p (W / d)).card := by
    apply card_le_card_of_injOn (fun b ↦ b / d)
    · intro b hb
      obtain ⟨hb',hd⟩ := mem_filter.mp (mem_coe.mp hb)
      exact source_quotient hW ha hb' hp hd
    · intro b hb c hc he
      obtain ⟨hb',hb''⟩ := mem_filter.mp (mem_coe.mp hb)
      obtain ⟨hc',hc''⟩ := mem_filter.mp (mem_coe.mp hc)
      exact quotient_inj (prefix_dvd ha hb' hp hb'') (prefix_dvd ha hc' hp hc'') he
  have hw : p^2 < W / d := twoLarge_width
    (source_quotient hW ha ha hp ⟨Set.Subset.rfl,self_agrees _ _⟩)
  obtain ⟨t,ht⟩ := target_quotient z W ha hm
  exact hs.trans ((h p (P.base_prime hp) _ hw t).trans ht)

theorem reserved_of_rough (h : RoughComparison)
    (hW : ∀ b ∈ P.R, b ≤ W) (z : ℤ) :
    ∃ f, P.Reserved (signedSites z W) f :=
  (fullQuota_of_rough h hW z).realize


end Problem
end Erdos708.Double
