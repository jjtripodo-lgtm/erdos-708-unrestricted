module
public import Erdos708.ChargeCaps
public import Erdos708.OccupiedSeedCapRepair

@[expose] public section


set_option warningAsError true

namespace Erdos708.LiteralChargeCaps

open Finset Erdos708.OccupiedSeedCapRepair

private theorem min_sum_le_sum_min {F : Type*} (s : Finset F) (e : F → ℕ) (t : ℕ) :
    min (∑ f ∈ s, e f) t ≤ ∑ f ∈ s, min (e f) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (Erdos708.ChargeCaps.capSplit (e a) (∑ f ∈ s, e f) t).trans
      (Nat.add_le_add_left ih _)

/-- A single-prime assignment certificate. Each charged fragment has a source
and a distinct literal destination, with height at least its charged
exponent. Pending originals need no current fragments. Other selected
sites and surplus exponent can be present freely. -/
theorem chargeCap {A F X : Type*} [DecidableEq A] [DecidableEq X]
    (sources pending : Finset A) (fragments : Finset F) (occupied : Finset X)
    (v : A → ℕ) (e : F → ℕ) (w : X → ℕ) (owner : F → A) (dst : F → X)
    (hsource : ∀ f ∈ fragments, owner f ∈ sources \ pending)
    (hwhole : ∀ a ∈ sources \ pending,
      v a ≤ ∑ f ∈ fragments with owner f = a, e f)
    (hdst : ∀ f ∈ fragments, dst f ∈ occupied)
    (hinj : Set.InjOn dst fragments)
    (hval : ∀ f ∈ fragments, e f ≤ w (dst f))
    (t : ℕ) :
    cap v sources t ≤ cap w occupied t + pending.card * t := by
  classical
  have hmain : cap v (sources \ pending) t ≤ ∑ f ∈ fragments, min (e f) t := calc
    cap v (sources \ pending) t ≤ ∑ a ∈ sources \ pending,
        ∑ f ∈ fragments with owner f = a, min (e f) t := by
      unfold cap
      refine Finset.sum_le_sum ?_
      intro a ha
      exact (min_le_min_right _ (hwhole a ha)).trans
        (min_sum_le_sum_min _ e t)
    _ = ∑ f ∈ fragments, min (e f) t := Finset.sum_fiberwise_of_maps_to hsource _
  have hpending : cap v (sources ∩ pending) t ≤ pending.card * t := calc
    cap v (sources ∩ pending) t ≤ ∑ _ ∈ sources ∩ pending, t :=
      Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    _ = (sources ∩ pending).card * t := by simp
    _ ≤ pending.card * t :=
      Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
  have hocc : (∑ f ∈ fragments, min (e f) t) ≤ cap w occupied t := calc
    (∑ f ∈ fragments, min (e f) t) ≤ ∑ f ∈ fragments, min (w (dst f)) t :=
      Finset.sum_le_sum (fun f hf => min_le_min_right _ (hval f hf))
    _ = ∑ x ∈ fragments.image dst, min (w x) t :=
      (Finset.sum_image (f := fun x => min (w x) t) hinj).symm
    _ ≤ cap w occupied t := by
      unfold cap
      exact Finset.sum_le_sum_of_subset (fun x hx => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
        exact hdst f hf)
  have hdis : Disjoint (sources \ pending) (sources ∩ pending) := by
    rw [Finset.disjoint_left]
    intro a hda hia
    exact (Finset.mem_sdiff.mp hda).2 (Finset.mem_inter.mp hia).2
  have hunion : (sources \ pending) ∪ (sources ∩ pending) = sources := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsum : cap v sources t =
      cap v (sources \ pending) t + cap v (sources ∩ pending) t := by
    conv_lhs => rw [← hunion]
    unfold cap
    exact Finset.sum_union hdis
  rw [hsum]
  exact Nat.add_le_add (hmain.trans hocc) hpending


/-- If padding an anchor ran short only because its entire physical prime
grid is already selected, it has no pending liability at any valuation cap. -/
theorem exhaustedAnchor (A : Finset ℕ) (S : Finset ℤ)
    (L : ℤ) (M W p d t : ℕ) (hp : p.Prime) (hW : M ≤ W)
    (hA : ∀ x ∈ A, 0 < x ∧ x ≤ M)
    (hgrid : ∀ y ∈ signedSites L W, (p : ℤ) ∣ y → y ∈ S) (ht : t ≤ d) :
    cap (fun x ↦ x.factorization p) A t ≤ cap (signedHeight p d) S t := by
  have layers (j : ℕ) (hjp : 0 < j) (hjd : j ≤ d) :
      (A.filter (fun x ↦ j ≤ x.factorization p)).card ≤
        (S.filter (fun y ↦ j ≤ signedHeight p d y)).card := by
    have hs : (A.filter fun x ↦ j ≤ x.factorization p) =
        (A.filter fun x ↦ p ^ j ∣ x) := by
      ext x
      simp only [Finset.mem_filter]
      exact and_congr_right fun hx ↦ (hp.pow_dvd_iff_le_factorization (hA x hx).1.ne').symm
    rw [hs]
    refine (signed_multiples_dominate A M W (p ^ j) L hA hW (pow_pos hp.pos _)).trans ?_
    refine Finset.card_le_card ?_
    intro y hy
    obtain ⟨hyI, hpow⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hgrid y hyI ?_, (signedHeight_layer_iff p d j y hp hjd).mpr hpow⟩
    have hdvd : (p : ℤ) ∣ ((p ^ j : ℕ) : ℤ) := by
      rw [Nat.cast_pow]
      exact dvd_pow_self (p : ℤ) (Nat.ne_of_gt hjp)
    exact hdvd.trans hpow
  have hcap := cap_tail_of_layer_counts (signedHeight p d) S
    (fun x ↦ x.factorization p) A d layers 0 t (Nat.zero_le _) ht
  simpa [cap] using hcap


/-- Readable finite certificate in literal signed-site terms. Fragments are
separately indexed so that a split block has more than one fragment;
distinctness is required on destinations only *within this base*. -/
structure SignedChargeCertificate (A : Finset ℕ) (S : Finset ℤ) (p : ℕ) where
  pending : Finset ℕ
  fragments : Finset ℕ
  owner : ℕ → ℕ
  destination : ℕ → ℤ
  exponent : ℕ → ℕ
  source : ∀ f ∈ fragments, owner f ∈ A \ pending
  whole : ∀ a ∈ A \ pending,
    a.factorization p ≤ ∑ f ∈ fragments with owner f = a, exponent f
  selected : ∀ f ∈ fragments, destination f ∈ S
  distinct : Set.InjOn destination fragments
  bounded : ∀ f ∈ fragments, exponent f ≤ sourceDepth A p
  divisible : ∀ f ∈ fragments, ((p ^ exponent f : ℕ) : ℤ) ∣ destination f

/-- A literal ledger supplies exactly the cap hypothesis of the terminal
coefficient-two assembly. Surplus valuations at the destination are allowed. -/
theorem signedChargeCap (A : Finset ℕ) (S : Finset ℤ) (p b t : ℕ)
    (hp : p.Prime) (C : SignedChargeCertificate A S p) (hb : C.pending.card ≤ b) :
    cap (fun x ↦ x.factorization p) A t ≤
      cap (signedHeight p (sourceDepth A p)) S t + b * t := by
  have h := chargeCap A C.pending C.fragments S (fun x ↦ x.factorization p)
    C.exponent (signedHeight p (sourceDepth A p)) C.owner C.destination C.source C.whole
    C.selected C.distinct (fun f hf ↦
      (signedHeight_layer_iff p (sourceDepth A p) (C.exponent f)
        (C.destination f) hp (C.bounded f hf)).mpr (C.divisible f hf)) t
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right t hb) _)




end Erdos708.LiteralChargeCaps
