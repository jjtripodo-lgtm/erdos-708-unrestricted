module
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


/-!
# Exact occupied-seed repair under cap-tail domination

A finite-site proof of the integral one-row repair theorem. Sites are distinct elements
of a finset; a site cannot be used both as a seed and as new repair.
-/

set_option warningAsError true

namespace Erdos708.OccupiedSeedCapRepair

open Finset

variable {α : Type*} [DecidableEq α]

/-- Sum of the heights of the literal sites after truncating at the given cutoff. -/
def cap (w : α → ℕ) (I : Finset α) (t : ℕ) : ℕ :=
  ∑ x ∈ I, min (w x) t

omit [DecidableEq α] in
private theorem cap_zero (w : α → ℕ) (I : Finset α) : cap w I 0 = 0 := by
  simp [cap]

private theorem cap_union (w : α → ℕ) (S T : Finset α) (t : ℕ)
    (h : Disjoint S T) :
    cap w (S ∪ T) t = cap w S t + cap w T t := by
  exact Finset.sum_union h

omit [DecidableEq α] in
private theorem cap_card (w : α → ℕ) (T : Finset α) (t : ℕ) :
    cap w T t ≤ T.card * t := by
  calc
    cap w T t ≤ ∑ _x ∈ T, t := Finset.sum_le_sum (fun _ _ ↦ min_le_right _ _)
    _ = _ := by simp

private theorem exists_top (w : α → ℕ) (F : Finset α) (k : ℕ)
    (hk : k ≤ F.card) :
    ∃ T ⊆ F, T.card = k ∧ ∀ x ∈ T, ∀ y ∈ F \ T, w y ≤ w x := by
  obtain ⟨U, hUF, hUk⟩ := Finset.exists_subset_card_eq hk
  have hnon : (F.powersetCard k).Nonempty :=
    ⟨U, Finset.mem_powersetCard.mpr ⟨hUF, hUk⟩⟩
  obtain ⟨T, hTF, hmax⟩ :=
    Finset.exists_max_image (F.powersetCard k) (fun V ↦ ∑ x ∈ V, w x) hnon
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hTF
  refine ⟨T, hsub, hcard, ?_⟩
  intro x hx y hy
  obtain ⟨hyF, hyT⟩ := Finset.mem_sdiff.mp hy
  have hyE : y ∉ T.erase x := fun hh ↦ hyT (Finset.mem_of_mem_erase hh)
  have hins : insert y (T.erase x) ∈ F.powersetCard k := by
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hyF ?_, ?_⟩
    · exact (Finset.erase_subset _ _).trans hsub
    · rw [Finset.card_insert_of_notMem hyE, Finset.card_erase_of_mem hx, hcard]
      have hh := Finset.card_pos.mpr ⟨x, hx⟩
      omega
  have hcomp := hmax _ hins
  rw [Finset.sum_insert hyE] at hcomp
  have hxsum := Finset.sum_erase_add T w hx
  omega

/-- A single choice of at most `k` fresh sites meets every cutoff exactly when
every occupied-seed deficit fits the rowwise ceiling `k*t`. The full-bank tail
condition compares increments, not just total supply. -/
theorem exists_repair_iff (w : α → ℕ) (I S : Finset α) (D : ℕ → ℕ) (d k : ℕ)
    (hSI : S ⊆ I) (hzero : D 0 = 0)
    (htail : ∀ z t : ℕ, z ≤ t → t ≤ d →
      cap w I z + D t ≤ cap w I t + D z) :
    (∃ T ⊆ I \ S, T.card ≤ k ∧ ∀ t ≤ d, D t ≤ cap w (S ∪ T) t) ↔
    (∀ t ≤ d, D t ≤ cap w S t + k * t) := by
  constructor
  · rintro ⟨T, hT, hcard, hpay⟩ t ht
    have hdis : Disjoint S T :=
      Finset.disjoint_left.mpr (fun _ hx hxT ↦ (Finset.mem_sdiff.mp (hT hxT)).2 hx)
    have hp := hpay t ht
    rw [cap_union _ _ _ _ hdis] at hp
    exact hp.trans <|
      Nat.add_le_add_left ((cap_card w T t).trans (Nat.mul_le_mul_right t hcard)) _
  · intro hbudget
    by_cases hk : k ≤ (I \ S).card
    · obtain ⟨T, hT, hcard, htop⟩ := exists_top w (I \ S) k hk
      refine ⟨T, hT, hcard.le, ?_⟩
      intro t ht
      let E := (I \ S) \ T
      let z := min t (E.sup w)
      have hzt : z ≤ t := min_le_left _ _
      have hzT : ∀ x ∈ T, z ≤ w x := by
        intro x hx
        exact (min_le_right _ _).trans (Finset.sup_le (htop x hx))
      have hE : cap w E z = cap w E t := by
        unfold cap
        refine Finset.sum_congr rfl ?_
        intro y hy
        have hyw : w y ≤ E.sup w := Finset.le_sup (f := w) hy
        change min (w y) (min t (E.sup w)) = min (w y) t
        omega
      have hSz : Disjoint S T :=
        Finset.disjoint_left.mpr (fun _ hx hxT ↦ (Finset.mem_sdiff.mp (hT hxT)).2 hx)
      have hsplit : (S ∪ T) ∪ E = I := by
        ext x
        simp only [Finset.mem_union, E, Finset.mem_sdiff]
        have hs : x ∈ S → x ∈ I := fun h ↦ hSI h
        have ht' : x ∈ T → x ∈ I ∧ x ∉ S := fun h ↦ Finset.mem_sdiff.mp (hT h)
        tauto
      have hdis : Disjoint (S ∪ T) E := by
        refine Finset.disjoint_left.mpr ?_
        intro x hx hy
        rcases Finset.mem_union.mp hx with hs | ht'
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 hs
        · exact (Finset.mem_sdiff.mp hy).2 ht'
      have hcapI (v : ℕ) : cap w I v = cap w (S ∪ T) v + cap w E v := by
        rw [← hsplit, cap_union _ _ _ _ hdis]
      have hcapT : cap w T z = k * z := by
        unfold cap
        calc
          (∑ x ∈ T, min (w x) z) = ∑ _x ∈ T, z :=
            Finset.sum_congr rfl fun x hx ↦ min_eq_right (hzT x hx)
          _ = _ := by simp [hcard]
      have hcapS : D z ≤ cap w (S ∪ T) z := by
        rw [cap_union _ _ _ _ hSz, hcapT]
        exact hbudget z (hzt.trans ht)
      have htail' := htail z t hzt ht
      rw [hcapI z, hcapI t, hE] at htail'
      omega
    · refine ⟨I \ S, Subset.rfl, Nat.le_of_lt (Nat.lt_of_not_ge hk), ?_⟩
      intro t ht
      have hsplit : S ∪ (I \ S) = I := Finset.union_sdiff_of_subset hSI
      rw [hsplit]
      have htail' := htail 0 t (Nat.zero_le t) ht
      simpa [hzero, cap_zero] using htail'


/-- The maximum of `ceil(max(0,D(t)-C_S(t))/t)` over positive cutoffs.
The value at depth zero is zero. -/
def minimumBudget (w : α → ℕ) (S : Finset α) (D : ℕ → ℕ) (d : ℕ) : ℕ :=
  (Finset.range (d + 1)).sup fun t ↦ (D t - cap w S t + (t - 1)) / t

omit [DecidableEq α] in
private theorem minimumBudget_le_iff (w : α → ℕ) (S : Finset α) (D : ℕ → ℕ)
    (d k : ℕ) (hzero : D 0 = 0) :
    minimumBudget w S D d ≤ k ↔ ∀ t ≤ d, D t ≤ cap w S t + k * t := by
  rw [minimumBudget, Finset.sup_le_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  by_cases ht : t = 0
  · simp [ht, hzero]
  · rw [Nat.div_le_iff_le_mul_add_pred (Nat.pos_of_ne_zero ht), Nat.mul_comm t k]
    omega

/-- The maximum of cutoff ceilings is the exact minimum fresh-site allowance. -/
theorem exists_repair_iff_minimumBudget (w : α → ℕ) (I S : Finset α)
    (D : ℕ → ℕ) (d k : ℕ) (hSI : S ⊆ I) (hzero : D 0 = 0)
    (htail : ∀ z t : ℕ, z ≤ t → t ≤ d →
      cap w I z + D t ≤ cap w I t + D z) :
    (∃ T ⊆ I \ S, T.card ≤ k ∧ ∀ t ≤ d, D t ≤ cap w (S ∪ T) t) ↔
    minimumBudget w S D d ≤ k :=
  (exists_repair_iff w I S D d k hSI hzero htail).trans
    (minimumBudget_le_iff w S D d k hzero).symm

omit [DecidableEq α] in
/-- Increasing the cutoff by one purchases exactly one unit from each site reaching
that layer. The sum does not count a site as a separate position in different layers. -/
theorem cap_succ (w : α → ℕ) (I : Finset α) (t : ℕ) :
    cap w I (t + 1) = cap w I t + (I.filter (fun x ↦ t + 1 ≤ w x)).card := by
  unfold cap
  calc
    (∑ x ∈ I, min (w x) (t + 1)) =
        ∑ x ∈ I, (min (w x) t + if t + 1 ≤ w x then 1 else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : t + 1 ≤ w x
      · simp [h, min_eq_right (by omega : t ≤ w x)]
      · simp [h, min_eq_left (by omega : w x ≤ t), min_eq_left (by omega : w x ≤ t + 1)]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp

variable {β : Type*}

omit [DecidableEq α] in
/-- Per-layer domination implies cap-tail domination. Source and target site types
may differ, e.g. positive natural inputs and arbitrary signed integer target sites. -/
theorem cap_tail_of_layer_counts (w : α → ℕ) (I : Finset α) (v : β → ℕ) (A : Finset β)
    (d : ℕ) (hlayers : ∀ j : ℕ, 0 < j → j ≤ d →
      (A.filter (fun x ↦ j ≤ v x)).card ≤ (I.filter (fun x ↦ j ≤ w x)).card)
    (z t : ℕ) (hzt : z ≤ t) (htd : t ≤ d) :
    cap w I z + cap v A t ≤ cap w I t + cap v A z := by
  induction t, hzt using Nat.le_induction with
  | base => rfl
  | succ t hzt ih =>
      have hp := ih (Nat.le_of_succ_le htd)
      have hl := hlayers (t + 1) (Nat.succ_pos t) htd
      rw [cap_succ v A t, cap_succ w I t]
      omega

/-- The exact fresh-site budget for any source/target whose per-layer
capacity comparison has already been established. -/
theorem exists_repair_source_iff_minimumBudget (w : α → ℕ) (I S : Finset α)
    (v : β → ℕ) (A : Finset β) (d k : ℕ) (hSI : S ⊆ I)
    (hlayers : ∀ j : ℕ, 0 < j → j ≤ d →
      (A.filter (fun x ↦ j ≤ v x)).card ≤ (I.filter (fun x ↦ j ≤ w x)).card) :
    (∃ T ⊆ I \ S, T.card ≤ k ∧ ∀ t ≤ d, cap v A t ≤ cap w (S ∪ T) t) ↔
    minimumBudget w S (cap v A) d ≤ k :=
  exists_repair_iff_minimumBudget w I S (cap v A) d k hSI (cap_zero v A)
    (cap_tail_of_layer_counts w I v A d hlayers)


/-- The interval comprises exactly `W` consecutive signed integers, starting at `L`. -/
def signedSites (L : ℤ) (W : ℕ) : Finset ℤ :=
  Finset.Ico L (L + (W : ℤ))

/-- Every set of positive source multiples up to `M` injects into the
multiples of the same modulus in any signed interval of width at least `M`.

The injection is a translation: the source multiple `r` maps to the
first multiple of `r` weakly above the left endpoint. -/
theorem signed_multiples_dominate (A : Finset ℕ) (M W r : ℕ) (L : ℤ)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M) (hW : M ≤ W) (hr : 0 < r) :
    (A.filter (fun x ↦ r ∣ x)).card ≤
      ((signedSites L W).filter (fun y ↦ (r : ℤ) ∣ y)).card := by
  let δ : ℤ := (-L) % (r : ℤ)
  have hr' : (0 : ℤ) < (r : ℤ) := Int.ofNat_lt.mpr hr
  have hδ₀ : 0 ≤ δ := Int.emod_nonneg _ (ne_of_gt hr')
  have hδr : δ < (r : ℤ) := Int.emod_lt_of_pos _ hr'
  have hlower : (r : ℤ) ∣ L + δ := by
    have h := Int.dvd_sub_self_of_emod_eq (a := -L) (b := (r : ℤ)) (c := δ) rfl
    simpa [sub_neg_eq_add, Int.add_comm] using h
  refine Finset.card_le_card_of_injOn (fun x : ℕ ↦ L + δ + (x : ℤ) - (r : ℤ)) ?_ ?_
  · intro x hx
    obtain ⟨hxA, hxDiv⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨hxpos, hxM⟩ := hA x hxA
    have hxlo : r ≤ x := Nat.le_of_dvd hxpos hxDiv
    apply Finset.mem_coe.mpr
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · change L + δ + (x : ℤ) - (r : ℤ) ∈ Finset.Ico L (L + (W : ℤ))
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · exact Int.dvd_sub (Int.dvd_add hlower (Int.natCast_dvd_natCast.mpr hxDiv)) (dvd_refl _)
  · intro x _ y _ he
    change L + δ + (x : ℤ) - (r : ℤ) = L + δ + (y : ℤ) - (r : ℤ) at he
    omega

/-- The prime height of a signed site. At zero any cutoff up to depth `d`
is paid in full. -/
def signedHeight (p d : ℕ) (x : ℤ) : ℕ :=
  if x = 0 then d else x.natAbs.factorization p

/-- At every cutoff in range, the signed height records exactly divisibility by
the corresponding prime power, including at zero. -/
theorem signedHeight_layer_iff (p d j : ℕ) (x : ℤ) (hp : p.Prime) (hj : j ≤ d) :
    j ≤ signedHeight p d x ↔ ((p ^ j : ℕ) : ℤ) ∣ x := by
  by_cases hx : x = 0
  · simp [signedHeight, hx, hj]
  · rw [signedHeight, ite_eq_right hx, ← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)]
    exact Int.natCast_dvd.symm

/-- The exact occupied-seed minimum on an actual signed interval for a prime row.
No prime-power supply hypothesis is assumed: an explicit translated injection
supplies every layer from the distinct positive source inputs. -/
theorem exists_signed_repair_iff_minimumBudget (A : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W p d k : ℕ) (hp : p.Prime) (hW : M ≤ W)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M) (hS : S ⊆ signedSites L W) :
    (∃ T ⊆ signedSites L W \ S, T.card ≤ k ∧ ∀ t ≤ d,
      cap (fun x ↦ x.factorization p) A t ≤ cap (signedHeight p d) (S ∪ T) t) ↔
    minimumBudget (signedHeight p d) S (cap (fun x ↦ x.factorization p) A) d ≤ k := by
  refine exists_repair_source_iff_minimumBudget _ _ _ _ _ _ _ hS ?_
  intro j _ hj
  have hsrc : (A.filter fun x ↦ j ≤ x.factorization p) = (A.filter fun x ↦ p ^ j ∣ x) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right fun hx ↦ (hp.pow_dvd_iff_le_factorization (hA x hx).1.ne').symm
  have htar : ((signedSites L W).filter fun x ↦ j ≤ signedHeight p d x) =
      ((signedSites L W).filter fun x ↦ ((p ^ j : ℕ) : ℤ) ∣ x) := by
    ext x
    simp only [Finset.mem_filter, signedHeight_layer_iff p d j x hp hj]
  rw [hsrc, htar]
  exact signed_multiples_dominate A M W (p ^ j) L hA hW (pow_pos hp.pos _)


/-- Largest source multiplicity of a prime in a single input. -/
def sourceDepth (A : Finset ℕ) (p : ℕ) : ℕ :=
  A.sup fun x ↦ x.factorization p

/-- Exact fresh-site budget for the whole capped prime row of the source. -/
def signedPrimeBudget (A : Finset ℕ) (S : Finset ℤ) (p : ℕ) : ℕ :=
  minimumBudget (signedHeight p (sourceDepth A p)) S
    (cap (fun x ↦ x.factorization p) A) (sourceDepth A p)

/-- The minimum is attained at its exact cardinality; at all cutoffs the selected
sites and seed are the same literal sets. -/
theorem exists_signed_repair_minimum (A : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W p : ℕ) (hp : p.Prime) (hW : M ≤ W)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M) (hS : S ⊆ signedSites L W) :
    ∃ T ⊆ signedSites L W \ S, T.card = signedPrimeBudget A S p ∧
      ∀ t ≤ sourceDepth A p,
        cap (fun x ↦ x.factorization p) A t ≤
          cap (signedHeight p (sourceDepth A p)) (S ∪ T) t := by
  let d := sourceDepth A p
  let k := signedPrimeBudget A S p
  obtain ⟨T, hT, hk, hpay⟩ :=
    (exists_signed_repair_iff_minimumBudget A S L M W p d k hp hW hA hS).mpr le_rfl
  refine ⟨T, hT, hk.antisymm ?_, hpay⟩
  exact (exists_signed_repair_iff_minimumBudget A S L M W p d T.card hp hW hA hS).mp
    ⟨T, hT, le_rfl, hpay⟩

omit [DecidableEq α] in
private theorem cap_mono_sites (w : α → ℕ) {S T : Finset α} (hST : S ⊆ T) (t : ℕ) :
    cap w S t ≤ cap w T t :=
  Finset.sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ ↦ Nat.zero_le _)

/-- Taking the deduplicated union of exact individual repairs gives a joint
upper bound. This is not an equality of joint and summed minimum costs. -/
theorem exists_signed_joint_repair (A P : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W : ℕ) (hP : ∀ p ∈ P, p.Prime) (hW : M ≤ W)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M) (hS : S ⊆ signedSites L W) :
    ∃ T ⊆ signedSites L W \ S, T.card ≤ ∑ p ∈ P, signedPrimeBudget A S p ∧
      ∀ p ∈ P, ∀ t ≤ sourceDepth A p,
        cap (fun x ↦ x.factorization p) A t ≤
          cap (signedHeight p (sourceDepth A p)) (S ∪ T) t := by
  classical
  let F (p : ℕ) : Finset ℤ := if hp : p.Prime then
    (exists_signed_repair_minimum A S L M W p hp hW hA hS).choose else ∅
  have hF (p : ℕ) (hmem : p ∈ P) : F p ⊆ signedSites L W \ S ∧
      (F p).card = signedPrimeBudget A S p ∧ ∀ t ≤ sourceDepth A p,
        cap (fun x ↦ x.factorization p) A t ≤
          cap (signedHeight p (sourceDepth A p)) (S ∪ F p) t := by
    simp only [F, dite_eq_left (hP p hmem)]
    exact (exists_signed_repair_minimum A S L M W p (hP p hmem) hW hA hS).choose_spec
  refine ⟨P.biUnion F, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hx'⟩ := Finset.mem_biUnion.mp hx
    exact (hF p hp).1 hx'
  · exact Finset.card_biUnion_le.trans <| Finset.sum_le_sum (fun p hp ↦ (hF p hp).2.1.le)
  · intro p hp t ht
    have hsub : S ∪ F p ⊆ S ∪ P.biUnion F :=
      Finset.union_subset_union Subset.rfl (Finset.subset_biUnion_of_mem F hp)
    exact ((hF p hp).2.2 t ht).trans (cap_mono_sites _ hsub _)

/-- Literal product consequence for the sum of one-prime repair prices. This
does not replace the occupied-seed bound by unrestricted coefficient two. -/
theorem exists_signed_product_repair (A : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W : ℕ) (hW : M ≤ W) (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hS : S ⊆ signedSites L W) :
    ∃ T ⊆ signedSites L W \ S,
      T.card ≤ ∑ p ∈ (∏ x ∈ A, x).primeFactors, signedPrimeBudget A S p ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ S ∪ T, y := by
  let a := ∏ x ∈ A, x
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x hx ↦ (hA x hx).1.ne')
  obtain ⟨T, hT, hcard, hpay⟩ :=
    exists_signed_joint_repair A a.primeFactors S L M W (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
      hW hA hS
  refine ⟨T, hT, hcard, ?_⟩
  by_cases hz : (0 : ℤ) ∈ S ∪ T
  · rw [Finset.prod_eq_zero hz rfl]
    exact dvd_zero _
  have hz' : ∀ x ∈ S ∪ T, x.natAbs ≠ 0 := fun x hx ↦
    Int.natAbs_ne_zero.mpr (fun he ↦ hz (he ▸ hx))
  rw [Int.natCast_dvd]
  change a ∣ (∏ y ∈ S ∪ T, y).natAbs
  have habs (B : Finset ℤ) : (∏ y ∈ B, y).natAbs = ∏ y ∈ B, y.natAbs := by
    induction B using Finset.induction_on with
    | empty => simp
    | insert x B hx ih => simp [Finset.prod_insert hx, Int.natAbs_mul, ih]
  rw [habs]
  apply (Nat.factorization_prime_le_iff_dvd ha (Finset.prod_ne_zero_iff.mpr hz')).mp
  intro p hp
  by_cases hpm : p ∈ a.primeFactors
  · rw [Nat.factorization_prod_apply (S := S ∪ T) hz']
    have hd : ∀ x ∈ A, x.factorization p ≤ sourceDepth A p := fun x hx ↦
      Finset.le_sup (f := fun x : ℕ ↦ x.factorization p) hx
    have hpay' := hpay p hpm (sourceDepth A p) le_rfl
    rw [Nat.factorization_prod_apply (S := A) (fun x hx ↦ (hA x hx).1.ne')]
    have hcapped : cap (fun x ↦ x.factorization p) A (sourceDepth A p) =
        ∑ x ∈ A, x.factorization p := by
      exact Finset.sum_congr rfl (fun x hx ↦ min_eq_left (hd x hx))
    rw [hcapped] at hpay'
    exact hpay'.trans (Finset.sum_le_sum (fun y hy ↦ by
      rw [signedHeight, ite_eq_right (Int.natAbs_ne_zero.mp (hz' y hy))]
      exact min_le_left _ _))
  · have hnp : ¬ p ∣ a := fun h ↦ hpm (Nat.mem_primeFactors.mpr ⟨hp, h, ha⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hnp]




end Erdos708.OccupiedSeedCapRepair
