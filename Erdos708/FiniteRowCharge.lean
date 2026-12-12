module
public import Erdos708.LiteralChargeCaps
public import Erdos708.FiniteHallTerminal

@[expose] public section


set_option warningAsError true

namespace Erdos708.FiniteRowCharge

open Finset Erdos708.OccupiedSeedCapRepair Erdos708.FiniteHallGreedy

/-- Sorting the two reserved exponents into lcm/gcd leaves every cap exact. -/
theorem reserve_minmax_cap (x y t : ℕ) :
    min (max x y) t + min (min x y) t = min x t + min y t := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, min_eq_left h, Nat.add_comm]
  · rw [max_eq_left (by omega : y ≤ x), min_eq_right (by omega : y ≤ x)]

/-- One concrete record per prime. A deferred row owns no fragment at this
prime and pays one pending ticket. For a nondeferred row the whole exponent
is split among the two actual legs, zero legs using no site. Nonzero legs
are required to land in the occupied nonreserve set, and no two such
legs can share a site at this prime. Different primes may share sites. -/
structure TwoLegLedger (A : Finset ℕ) (reserve : Finset ℕ)
    (R V : Finset ℤ) (p : ℕ) where
  pending : Finset ℕ
  exponent : ℕ × Bool → ℕ
  destination : ℕ × Bool → ℤ
  whole : ∀ a ∈ (A \ reserve) \ pending,
    exponent (a, false) + exponent (a, true) = a.factorization p
  selected : ∀ f : ℕ × Bool, f.1 ∈ (A \ reserve) \ pending →
    0 < exponent f → destination f ∈ V \ R
  distinct : ∀ f g : ℕ × Bool, f.1 ∈ (A \ reserve) \ pending →
    g.1 ∈ (A \ reserve) \ pending → 0 < exponent f → 0 < exponent g →
    destination f = destination g → f = g
  divisible : ∀ f : ℕ × Bool, f.1 ∈ (A \ reserve) \ pending →
    0 < exponent f → ((p ^ exponent f : ℕ) : ℤ) ∣ destination f

private theorem rowDepth_of_mem (A : Finset ℕ) (p a : ℕ) (ha : a ∈ A) :
    a.factorization p ≤ sourceDepth A p :=
  Finset.le_sup (f := fun x : ℕ ↦ x.factorization p) ha

/-- Instantiate the #1501 fragment table from two indexed arithmetic legs,
not from a valuation inequality. -/
theorem nonreserve_cap (A C : Finset ℕ) (R V : Finset ℤ) (p b t : ℕ)
    (hp : p.Prime) (row : TwoLegLedger A C R V p) (htickets : row.pending.card ≤ b) :
    cap (fun x ↦ x.factorization p) (A \ C) t ≤
      cap (signedHeight p (sourceDepth A p)) (V \ R) t + b*t := by
  classical
  let F := (((A \ C) \ row.pending).product (Finset.univ : Finset Bool)).filter
    (fun f ↦ 0 < row.exponent f)
  have memF (f : ℕ × Bool) : f ∈ F ↔ f.1 ∈ (A \ C) \ row.pending ∧ 0 < row.exponent f := by
    simp [F]
  have hwhole : ∀ a ∈ (A \ C) \ row.pending,
      a.factorization p ≤ ∑ f ∈ F with f.1 = a, row.exponent f := by
    intro a ha
    have hset : F.filter (fun f ↦ f.1 = a) =
        ({(a,false), (a,true)} : Finset (ℕ × Bool)).filter (fun f ↦ 0 < row.exponent f) := by
      ext ⟨z,j⟩
      cases j <;> simp_all [Finset.mem_filter, and_comm]
    rw [hset, Finset.sum_filter]
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [← row.whole a ha]
    split <;> split <;> omega
  have hcap := Erdos708.LiteralChargeCaps.chargeCap (A \ C) row.pending F (V \ R)
    (fun x ↦ x.factorization p) row.exponent (signedHeight p (sourceDepth A p))
    Prod.fst row.destination (fun f hf ↦ ((memF f).mp hf).1) hwhole
    (fun f hf ↦ row.selected f ((memF f).mp hf).1 ((memF f).mp hf).2)
    (fun f hf g hg he ↦ row.distinct f g ((memF f).mp hf).1 ((memF g).mp hg).1
      ((memF f).mp hf).2 ((memF g).mp hg).2 he)
    (fun f hf ↦ by
      obtain ⟨hfrow, hfpos⟩ := (memF f).mp hf
      have hsrc := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hfrow).1).1
      have hw := row.whole f.1 hfrow
      have hd := rowDepth_of_mem A p f.1 hsrc
      have hbound : row.exponent f ≤ sourceDepth A p := by
        obtain ⟨a,j⟩ := f
        change row.exponent (a,false) + row.exponent (a,true) = a.factorization p at hw
        change a.factorization p ≤ sourceDepth A p at hd
        cases j <;> omega
      exact (signedHeight_layer_iff p (sourceDepth A p) (row.exponent f)
        (row.destination f) hp hbound).mpr (row.divisible f hfrow hfpos)) t
  exact hcap.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t htickets) _)

/-- Abstract layer dominance of the real reserved pair, over the source
depth used by the entire family. -/
theorem reserve_cap (A : Finset ℕ) (R : Finset ℤ) (a b p t : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hA : ∀ x ∈ A, 0 < x)
    (hp : p.Prime) (ht : t ≤ sourceDepth A p)
    (hlayers : ∀ d : ℕ, (({a,b} : Finset ℕ).filter (fun z ↦ d ∣ z)).card ≤
      (R.filter (fun y ↦ (d : ℤ) ∣ y)).card) :
    cap (fun x ↦ x.factorization p) {a,b} t ≤
      cap (signedHeight p (sourceDepth A p)) R t := by
  have h : ∀ j : ℕ, 0 < j → j ≤ sourceDepth A p →
      (({a,b} : Finset ℕ).filter (fun x ↦ j ≤ x.factorization p)).card ≤
        (R.filter (fun y ↦ j ≤ signedHeight p (sourceDepth A p) y)).card := by
    intro j _ hj
    have hsrc : (({a,b} : Finset ℕ).filter (fun x ↦ j ≤ x.factorization p)) =
        ({a,b} : Finset ℕ).filter (fun x ↦ p^j ∣ x) := by
      ext x
      simp only [Finset.mem_filter]
      refine and_congr_right fun hx ↦ (hp.pow_dvd_iff_le_factorization ?_).symm
      apply ne_of_gt
      apply hA x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    rw [hsrc]
    exact (hlayers (p^j)).trans (Finset.card_le_card (fun x hx ↦ by
      obtain ⟨hr, hx'⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hr, (signedHeight_layer_iff p (sourceDepth A p) j x hp hj).mpr hx'⟩))
  have hc := cap_tail_of_layer_counts (signedHeight p (sourceDepth A p)) R
    (fun x ↦ x.factorization p) {a,b} (sourceDepth A p) h 0 t (Nat.zero_le _) ht
  simpa [cap] using hc

/-- Combine the independent reserve-paid and nonreserve-paid caps. -/
theorem assembled_cap (A : Finset ℕ) (R V : Finset ℤ) (a b p B t : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hA : ∀ x ∈ A, 0 < x)
    (hp : p.Prime) (ht : t ≤ sourceDepth A p) (hRV : R ⊆ V)
    (hlayers : ∀ d : ℕ, (({a,b} : Finset ℕ).filter (fun z ↦ d ∣ z)).card ≤
      (R.filter (fun y ↦ (d : ℤ) ∣ y)).card)
    (row : TwoLegLedger A {a,b} R V p) (htickets : row.pending.card ≤ B) :
    cap (fun x ↦ x.factorization p) A t ≤
      cap (signedHeight p (sourceDepth A p)) V t + B*t := by
  have hrows : ({a,b} : Finset ℕ) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hres := reserve_cap A R a b p t ha hb hA hp ht hlayers
  have hnr := nonreserve_cap A {a,b} R V p B t hp row htickets
  have hs := Finset.sum_sdiff (f := fun x : ℕ ↦ min (x.factorization p) t) hrows
  have hv := Finset.sum_sdiff (f := fun y : ℤ ↦ min (signedHeight p (sourceDepth A p) y) t) hRV
  simp only [cap] at hres hnr ⊢
  rw [← hs, ← hv]
  omega

/-- A prime-independent factorization and placement of original rows,
with zero to two nonunit paid integers and one arbitrary deferred factor
per row. The deferred factor can contain both blocks of a low-rank row. -/
structure FactorPlacement (A C : Finset ℕ) (R V : Finset ℤ) where
  factor : ℕ × Bool → ℕ
  rest : ℕ → ℕ
  site : ℕ × Bool → ℤ
  factor_nonzero : ∀ f : ℕ × Bool, f.1 ∈ A \ C → factor f ≠ 0
  rest_nonzero : ∀ a ∈ A \ C, rest a ≠ 0
  product : ∀ a ∈ A \ C, factor (a,false)*factor (a,true)*rest a = a
  selected : ∀ f : ℕ × Bool, f.1 ∈ A \ C → factor f ≠ 1 → site f ∈ V \ R
  divisible : ∀ f : ℕ × Bool, f.1 ∈ A \ C → factor f ≠ 1 → (factor f : ℤ) ∣ site f
  distinct : ∀ f g : ℕ × Bool, f.1 ∈ A \ C → g.1 ∈ A \ C →
    factor f ≠ 1 → factor g ≠ 1 → site f = site g → f = g

/-- A deferred factor consumes exactly one per-prime ticket for each prime
it contains; this also covers the original full exponent if the row split
were not coprime. -/
def deferredRows {A C : Finset ℕ} {R V : Finset ℤ}
    (F : FactorPlacement A C R V) (p : ℕ) : Finset ℕ :=
  (A \ C).filter (fun a ↦ p ∣ F.rest a)

/-- Ticket accounting is double-counting a literal row/prime incidence
table, independent of any valuations or placement choices. -/
theorem ticket_count {A C : Finset ℕ} {R V : Finset ℤ}
    (F : FactorPlacement A C R V) (P : Finset ℕ) :
    (∑ p ∈ P, (deferredRows F p).card) =
      ∑ a ∈ A \ C, (P.filter (fun p ↦ p ∣ F.rest a)).card := by
  simp_rw [deferredRows, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- The two lcm/gcd exponent payments have precisely the same cap as
the two original distinct rows, for every cutoff. -/
theorem reserve_cap_identity (a b p t : ℕ) (hab : a ≠ b) :
    min (max (a.factorization p) (b.factorization p)) t +
      min (min (a.factorization p) (b.factorization p)) t =
      cap (fun x ↦ x.factorization p) {a,b} t := by
  rw [reserve_minmax_cap, cap, Finset.sum_insert (by simpa using hab), Finset.sum_singleton]

/-- The kernel manufactures every prime fragment from the actual factors
and locations. No per-prime valuation inequality or selected height is
required from the arithmetic caller. -/
def ledgerOfFactors {A C : Finset ℕ} {R V : Finset ℤ}
    (F : FactorPlacement A C R V) (p : ℕ) (hp : p.Prime) :
    TwoLegLedger A C R V p where
  pending := deferredRows F p
  exponent f := (F.factor f).factorization p
  destination := F.site
  whole a ha := by
    obtain ⟨hac, hnot⟩ := Finset.mem_sdiff.mp ha
    have hd : ¬ p ∣ F.rest a := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hac,h⟩)
    have hf := F.product a hac
    calc
      (F.factor (a,false)).factorization p + (F.factor (a,true)).factorization p =
          (F.factor (a,false)*F.factor (a,true)*F.rest a).factorization p := by
        rw [Nat.factorization_mul
          (mul_ne_zero (F.factor_nonzero (a,false) hac) (F.factor_nonzero (a,true) hac))
          (F.rest_nonzero a hac), Nat.factorization_mul
          (F.factor_nonzero (a,false) hac) (F.factor_nonzero (a,true) hac)]
        simp [Nat.factorization_eq_zero_of_not_dvd hd]
      _ = a.factorization p := congrArg (fun z : ℕ ↦ z.factorization p) hf
  selected f hf hpos := by
    refine F.selected f (Finset.mem_sdiff.mp hf).1 ?_
    intro he
    simp [he] at hpos
  distinct f g hf hg hfp hgp he := by
    refine F.distinct f g (Finset.mem_sdiff.mp hf).1 (Finset.mem_sdiff.mp hg).1 ?_ ?_ he
    · intro h
      simp [h] at hfp
    · intro h
      simp [h] at hgp
  divisible f hf hpos := by
    have h1 : F.factor f ≠ 1 := by
      intro h
      simp [h] at hpos
    have hd := hp.pow_dvd_iff_le_factorization (k := (F.factor f).factorization p) (F.factor_nonzero f (Finset.mem_sdiff.mp hf).1)
    exact (Int.natCast_dvd_natCast.mpr (hd.mpr le_rfl)).trans
      (F.divisible f (Finset.mem_sdiff.mp hf).1 h1)

/-- The strict finite terminal now consumes a concrete original-row
factor/placement witness in place of its opaque valuation inequalities. -/
theorem cover_of_factor_placements {Q D : Type} [Fintype Q] [DecidableEq D]
    (A : Finset ℕ) (L : ℤ) (M W K a b : ℕ)
    (typeOf : Q → D) (bank : D → Finset ℤ) (mult : D → ℕ)
    (first second : List (Finset ℤ)) (pending : ℕ → ℕ)
    (hK : 2 ≤ K) (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hW : M ≤ W) (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hcount : Fintype.card Q + first.length ≤ K-2)
    (hparts : second.length ≤ first.length)
    (hbank : ∀ d, bank d ⊆ signedSites L W)
    (hcnt : ∀ d, ((Finset.univ : Finset Q).filter (fun q ↦ typeOf q = d)).card ≤ mult d)
    (hHall : ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ d ∈ S, mult d) ≤ (S.biUnion bank).card)
    (hF : ∀ B ∈ first, B ⊆ signedSites L W ∧ K ≤ B.card)
    (hS : ∀ B ∈ second, B ⊆ signedSites L W ∧ 2*K-2 ≤ B.card)
    (hbudget : 2 + Fintype.card Q + first.length + second.length +
      (∑ p ∈ (∏ x ∈ A, x).primeFactors, pending p) ≤ 2*A.card-2)
    (hplaced : ∀ (R : Finset ℤ) (f : Q → ℤ) (T V : Finset ℤ),
      R ⊆ signedSites L W → R.card = 2 →
      (∀ d : ℕ, (({a,b} : Finset ℕ).filter (fun z ↦ d ∣ z)).card ≤
        (R.filter (fun y ↦ (d : ℤ) ∣ y)).card) →
      Function.Injective f → (∀ q, f q ∈ bank (typeOf q) \ R) →
      Allocation (R ∪ Finset.univ.image f) first T → Allocation T second V →
      ∃ F : FactorPlacement A {a,b} R V,
        ∀ p ∈ (∏ x ∈ A, x).primeFactors, (deferredRows F p).card ≤ pending p) :
    ∃ X ⊆ signedSites L W, X.card ≤ 2*A.card-2 ∧
      ((∏ x ∈ A, x : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  apply Erdos708.FiniteHallTerminal.cover_of_capped_hall A L M W K a b typeOf bank mult
    first second pending hK ha hb hab hW hA hcount hparts hbank hcnt hHall hF hS hbudget
  intro R f T V hRU hRc hRl hf hfe ht hv p hpMem t htt
  obtain ⟨F, hpend⟩ := hplaced R f T V hRU hRc hRl hf hfe ht hv
  have hHU : Finset.univ.image f ⊆ signedSites L W := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    exact hbank _ (Finset.mem_sdiff.mp (hfe q)).1
  obtain ⟨hrht, htu, _⟩ := allocation_facts ht (Finset.union_subset hRU hHU)
    (fun B hB ↦ (hF B hB).1)
  obtain ⟨htv, _, _⟩ := allocation_facts hv htu (fun B hB ↦ (hS B hB).1)
  have hRV : R ⊆ V := Finset.subset_union_left.trans (hrht.trans htv)
  have hp := Nat.prime_of_mem_primeFactors hpMem
  exact assembled_cap A R V a b p (pending p) t ha hb (fun x hx ↦ (hA x hx).1)
    hp htt hRV hRl (ledgerOfFactors F p hp) (hpend p hpMem)


end Erdos708.FiniteRowCharge
