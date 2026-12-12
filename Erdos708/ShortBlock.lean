module
public import Erdos708.HallFrontier

@[expose] public section

set_option warningAsError true
namespace Erdos708.ShortBlock
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows

/-- The finite list of positive-exponent layers actually demanded at p.
No extra assumption that A contains its ambient width is needed. -/
def layers (A : Finset ℕ) (p : ℕ) := Finset.Icc 1 (sourceDepth A p)
def demand (A : Finset ℕ) (q : ℕ) := (A.filter (fun x ↦ q ∣ x)).card
def danger (A : Finset ℕ) (z : ℤ) (M L k p : ℕ) :=
  (layers A p).filter (fun j ↦
    (menu z M (p^j)).card - demand A (p^j) ≤ min (k-1) (L / p^j))

/-- Only one grid per base is marked, even when several of its powers
are dangerous. Empty palettes mark no grid. -/
def safe (A : Finset ℕ) (z : ℤ) (M L k : ℕ) : Finset ℤ := by
  classical
  exact (signedSites z M).filter (fun y ↦ ∀ p ∈ (∏ x ∈ A, x).primeFactors,
    ∀ h : (danger A z M L k p).Nonempty, ¬ ((p^(danger A z M L k p).min' h : ℕ) : ℤ) ∣ y)

theorem safe_subset (A : Finset ℕ) (z : ℤ) (M L k : ℕ) :
    safe A z M L k ⊆ signedSites z M := filter_subset _ _

theorem avoid {A : Finset ℕ} {z : ℤ} {M L k p j : ℕ} {y : ℤ}
    (hy : y ∈ safe A z M L k) (hp : p ∈ (∏ x ∈ A, x).primeFactors)
    (hj : j ∈ danger A z M L k p) : ¬ ((p^j : ℕ) : ℤ) ∣ y := by
  intro hd
  have hn : (danger A z M L k p).Nonempty := ⟨j,hj⟩
  exact (mem_filter.mp hy).2 p hp hn
    ((Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (min'_le _ j hj))).trans hd)

/-- The deletion budget is bounded both by the number chosen and by the
signed spacing of hits in one short block. -/
theorem losses {T : Finset ℤ} {u : ℤ} {L k q : ℕ}
    (hT : T ⊆ signedSites u (L+1)) (hc : T.card = k) (hq : 0 < q) :
    (T.filter (fun y ↦ (q : ℤ) ∣ y)).card ≤ min k (L/q+1) := by
  apply le_min
  · exact (card_filter_le _ _).trans hc.le
  · have hsub : T.filter (fun y ↦ (q : ℤ) ∣ y) ⊆ menu u (L+1) q := by
      intro y hy
      exact mem_filter.mpr ⟨hT (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    have hu := HallFrontier.grid_upper u (L+1) q hq
    rw [show L+1+q-1 = L+q by omega,Nat.add_div_right _ hq] at hu
    exact (card_le_card hsub).trans hu

/-- Pointwise layer survival after deleting the selected sites. -/
theorem survives (A : Finset ℕ) (z u : ℤ) (M L k : ℕ) (T : Finset ℤ)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hs : T ⊆ safe A z M L k) (hT : T ⊆ signedSites u (L+1)) (hc : T.card = k)
    (p : ℕ) (hp : p ∈ (∏ x ∈ A, x).primeFactors) (j : ℕ) (hj : j ∈ layers A p) :
    demand A (p^j) ≤ ((signedSites z M \ T).filter (fun y ↦ ((p^j : ℕ) : ℤ) ∣ y)).card := by
  let q := p^j
  have hq : 0 < q := pow_pos (Nat.prime_of_mem_primeFactors hp).pos j
  let F := T.filter (fun y ↦ (q : ℤ) ∣ y)
  have hf : F ⊆ menu z M q := by
    intro y hy
    obtain ⟨hyt,hd⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨safe_subset _ _ _ _ _ (hs hyt),hd⟩
  have he : (signedSites z M \ T).filter (fun y ↦ ((p^j : ℕ) : ℤ) ∣ y) = menu z M q \ F := by
    ext y
    simp only [menu,F,q,mem_filter,mem_sdiff]
    tauto
  rw [he,card_sdiff_of_subset hf]
  have hb : demand A q ≤ (menu z M q).card :=
    signed_multiples_dominate A M M q z hA le_rfl hq
  by_cases hd : j ∈ danger A z M L k p
  · have hz : F = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyt,hyq⟩ := mem_filter.mp hy
      exact avoid (hs hyt) hp hd hyq
    rwa [hz,card_empty,Nat.sub_zero]
  · have hl : ¬ (menu z M q).card - demand A q ≤ min (k-1) (L/q) :=
      fun h ↦ hd (mem_filter.mpr ⟨hj,h⟩)
    have hlim : F.card ≤ min k (L/q+1) := losses hT hc hq
    change demand A q ≤ _
    omega


/-- If the safe-site count beats the partition budget, a literal short
block contains k safe points, including the possible short final block. -/
theorem extract (S : Finset ℤ) (z : ℤ) (M L k : ℕ)
    (hS : S ⊆ signedSites z M)
    (hsize : (k-1)*((M+L)/(L+1)) < S.card) :
    ∃ u : ℤ, ∃ T ⊆ S, T ⊆ signedSites u (L+1) ∧ T.card = k := by
  let C := (M+L)/(L+1)
  let f := fun y : ℤ ↦ (y-z).toNat/(L+1)
  have hC : M ≤ C*(L+1) := by
    have hrem := Nat.mod_lt (M+L) (show 0 < L+1 by omega)
    have hd := Nat.mod_add_div (M+L) (L+1)
    rw [Nat.mul_comm (L+1)] at hd
    unfold C
    omega
  have all : S.filter (fun y ↦ f y ∈ range C) = S := by
    apply filter_true_of_mem
    intro y hy
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hS hy)
    have hlt : (y-z).toNat < C*(L+1) := by omega
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (show 0 < L+1 by omega)).mpr hlt)
  have hsum := sum_card_fiberwise_eq_card_filter S (range C) f
  rw [all] at hsum
  have hex : ∃ i ∈ range C, k ≤ (S.filter (fun y ↦ f y = i)).card := by
    by_contra! h
    have hle := sum_le_sum (s := range C)
      (fun i hi ↦ Nat.le_sub_one_of_lt (h i hi))
    rw [hsum,sum_const_nat (m := k-1) (fun _ _ ↦ rfl),card_range,Nat.mul_comm] at hle
    exact (not_lt_of_ge hle) hsize
  obtain ⟨i,_,hbig⟩ := hex
  obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hbig
  refine ⟨z+↑(i*(L+1)), T, hT.trans (filter_subset _ _), ?_, hcard⟩
  intro y hy
  obtain ⟨hs,hi⟩ := mem_filter.mp (hT hy)
  have hl := (mem_Ico.mp (hS hs)).1
  have hlow := Nat.div_mul_le_self (y-z).toNat (L+1)
  have hhigh := Nat.lt_mul_div_succ (y-z).toNat (show 0 < L+1 by omega)
  unfold f at hi
  rw [hi] at hlow hhigh
  rw [Nat.mul_comm (L+1),Nat.add_mul,one_mul] at hhigh
  exact mem_Ico.mpr ⟨by omega,by omega⟩

/-- Literal layer dominance implies product divisibility with no
additional sites. In particular the exact deletion set is respected. -/
theorem product (A : Finset ℕ) (z u : ℤ) (M L k : ℕ) (T : Finset ℤ)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hs : T ⊆ safe A z M L k) (hT : T ⊆ signedSites u (L+1)) (hc : T.card = k) :
    ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ signedSites z M \ T, y := by
  let V := signedSites z M \ T
  have hh : ∀ p ∈ (∏ x ∈ A, x).primeFactors, ∀ t ≤ sourceDepth A p,
      cap (fun x ↦ x.factorization p) A t ≤
        cap (signedHeight p (sourceDepth A p)) V t + 0*t := by
    intro p hp t ht
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hl : ∀ j : ℕ, 0 < j → j ≤ sourceDepth A p →
        (A.filter (fun x ↦ j ≤ x.factorization p)).card ≤
        (V.filter (fun y ↦ j ≤ signedHeight p (sourceDepth A p) y)).card := by
      intro j hj hdepth
      have ha : A.filter (fun x ↦ j ≤ x.factorization p) =
          A.filter (fun x ↦ p^j ∣ x) := by
        ext x
        simp only [mem_filter]
        exact and_congr_right fun hx ↦ (hpr.pow_dvd_iff_le_factorization (hA x hx).1.ne').symm
      rw [ha]
      simp only [signedHeight_layer_iff p (sourceDepth A p) j _ hpr hdepth]
      exact survives A z u M L k T hA hs hT hc p hp j (mem_Icc.mpr ⟨hj,hdepth⟩)
    have hcap := cap_tail_of_layer_counts (signedHeight p (sourceDepth A p)) V
      (fun x ↦ x.factorization p) A (sourceDepth A p) hl 0 t (Nat.zero_le _) ht
    simpa [cap] using hcap
  obtain ⟨B,_,hb,hdiv⟩ := PendingProduct.exists_signed_product_of_pending
    A V z M M (fun _ ↦ 0) le_rfl hA sdiff_subset hh
  have hb0 : B = ∅ := card_eq_zero.mp (by simpa using hb)
  simpa [hb0,V] using hdiv

/-- All that remains here is a safe-site supply estimate. The analytic
or finite certificate providing that estimate is outside this theorem. -/
theorem cover (A : Finset ℕ) (z : ℤ) (M L k : ℕ)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hsize : (k-1)*((M+L)/(L+1)) < (safe A z M L k).card) :
    ∃ X ⊆ signedSites z M, X.card = M-k ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨u,T,hs,hT,hc⟩ := extract _ z M L k (safe_subset A z M L k) hsize
  refine ⟨signedSites z M \ T,sdiff_subset,?_,product A z u M L k T hA hs hT hc⟩
  rw [card_sdiff_of_subset (hs.trans (safe_subset A z M L k)),hc]
  simp [signedSites,Int.card_Ico]

end Erdos708.ShortBlock
