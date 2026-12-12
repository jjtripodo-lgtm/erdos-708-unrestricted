module
public import Erdos708.IntegerTangent

@[expose] public section


set_option warningAsError true
namespace Erdos708.HallFrontier
open Finset Erdos708.TwoReservedRows Erdos708.OccupiedSeedCapRepair

/-- The signed interval grid has at most the ceiling count. Translate by
its first actual multiple, so the argument works also across zero. -/
theorem grid_upper (L : ℤ) (W d : ℕ) (hd : 0 < d) :
    (menu L W d).card ≤ (W + d - 1) / d := by
  rcases (menu L W d).eq_empty_or_nonempty with h|h
  · simp [h]
  let z := (menu L W d).min' h
  obtain ⟨hz,hzd⟩ := mem_filter.mp (show z ∈ menu L W d from min'_mem _ h)
  have hzlo := (mem_Ico.mp hz).1
  have least : ∀ y ∈ menu L W d, z ≤ y := fun y hy ↦ min'_le _ y hy
  have hdv : ∀ y ∈ menu L W d, d ∣ (y-z).toNat := by
    intro y hy
    apply Int.natCast_dvd_natCast.mp
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (least y hy))]
    exact dvd_sub (mem_filter.mp hy).2 hzd
  have hc : W ≤ ((W+d-1)/d)*d := by
    have hm := Nat.mod_lt (W+d-1) hd
    have he := Nat.mod_add_div (W+d-1) d
    rw [Nat.mul_comm d] at he
    omega
  rw [← card_range ((W+d-1)/d)]
  refine card_le_card_of_injOn (fun y : ℤ ↦ (y-z).toNat/d) ?_ ?_
  · intro y hy
    have hh := (mem_Ico.mp (mem_filter.mp (mem_coe.mp hy)).1).2
    have hz := least y hy
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by omega))
  · intro x hx y hy hxy
    have he := congrArg (fun n : ℕ ↦ n*d) hxy
    change (x-z).toNat/d*d = (y-z).toNat/d*d at he
    rw [Nat.div_mul_cancel (hdv x hx), Nat.div_mul_cancel (hdv y hy)] at he
    have h1 := least x hx
    have h2 := least y hy
    omega

theorem pair_upper (L : ℤ) (W d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (menu L W d ∩ menu L W e).card ≤ (W + d.lcm e - 1) / d.lcm e := by
  apply le_trans _ (grid_upper L W _ (Nat.lcm_pos hd he))
  apply card_le_card
  intro y hy
  obtain ⟨hu,hv⟩ := mem_inter.mp hy
  obtain ⟨hs,hdu⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hs,Int.natCast_dvd.mpr (Nat.lcm_dvd_iff.mpr
    ⟨Int.natCast_dvd.mp hdu,Int.natCast_dvd.mp (mem_filter.mp hv).2⟩)⟩

variable {D : Type} [DecidableEq D]
def incidences (m : D → ℕ) (w : ℕ) (S : Finset D) : ℕ := ∑ i ∈ S, w / m i
def overlaps (m : D → ℕ) (w : ℕ) (S : Finset D) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (w + (m i).lcm (m j) - 1) / (m i).lcm (m j)

/-- A single integer witness k certifies this union in every signed
interval of width at least w. No physical interval scan is needed. -/
theorem tangent_screen (m : D → ℕ) (hm : ∀ i, 0 < m i) (S : Finset D)
    (w W : ℕ) (L : ℤ) (hw : w ≤ W) (k need : ℕ)
    (h : overlaps m w S + (need-1)*(k*(k+1)) < 2*k*incidences m w S) :
    need ≤ (S.biUnion (fun i ↦ menu L W (m i))).card := by
  have hsub : S.biUnion (fun i ↦ menu L w (m i)) ⊆ S.biUnion (fun i ↦ menu L W (m i)) := by
    apply biUnion_mono
    intro i _ x hx
    obtain ⟨hsite,hd⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ico.mp hsite
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,by omega⟩,hd⟩
  refine le_trans (IntegerTangent.screen _ _ k _ _ _ ?_ ?_ h) (card_le_card hsub)
  · exact sum_le_sum (fun i _ ↦ menu_card_ge_of_mul_le L w _ _ (hm i) (Nat.mul_div_le _ _))
  · exact sum_le_sum (fun i _ ↦ sum_le_sum (fun j _ ↦ pair_upper L w _ _ (hm i) (hm j)))


variable [Fintype D]
/-- All types whose banks are already contained in one of the chosen
generator banks. Their multiplicities must be charged, not just those
of the minimal generators. -/
def upward (m : D → ℕ) (G : Finset D) : Finset D :=
  univ.filter (fun i ↦ ∃ g ∈ G, m g ∣ m i)

def anti (m : D → ℕ) (G : Finset D) : Prop :=
  ∀ i ∈ G, ∀ j ∈ G, m i ∣ m j → i = j

omit [Fintype D] [DecidableEq D] in
theorem generators (m : D → ℕ) (hm : ∀ i, 0 < m i) (hinj : Function.Injective m)
    (S : Finset D) (hs : S.Nonempty) :
    ∃ G ⊆ S, G.Nonempty ∧ anti m G ∧ ∀ i ∈ S, ∃ g ∈ G, m g ∣ m i := by
  let G := S.filter (fun i ↦ ∀ j ∈ S, m j ∣ m i → m i ≤ m j)
  have hgen : ∀ i ∈ S, ∃ g ∈ G, m g ∣ m i := by
    intro i hi
    let B := S.filter (fun j ↦ m j ∣ m i)
    obtain ⟨g,hg,hmin⟩ := exists_min_image B m ⟨i,mem_filter.mpr ⟨hi,dvd_refl _⟩⟩
    obtain ⟨hgs,hgd⟩ := mem_filter.mp hg
    exact ⟨g,mem_filter.mpr ⟨hgs,fun j hj hd ↦
      hmin j (mem_filter.mpr ⟨hj,hd.trans hgd⟩)⟩,hgd⟩
  obtain ⟨x,hx⟩ := hs
  obtain ⟨g,hg,_⟩ := hgen x hx
  refine ⟨G,filter_subset _ _,⟨g,hg⟩,?_,hgen⟩
  intro i hi j hj hd
  exact hinj ((Nat.le_of_dvd (hm j) hd).antisymm
    ((mem_filter.mp hj).2 i (mem_filter.mp hi).1 hd))

omit [DecidableEq D] in
/-- Exact upward-divisibility closure. Only antichains must be tested;
the left hand side includes all their multiples. -/
theorem compressed (m mult : D → ℕ) (hm : ∀ i, 0 < m i) (hinj : Function.Injective m)
    (L : ℤ) (W K : ℕ)
    (h : ∀ G : Finset D, G.Nonempty → anti m G →
      2 + min (K-2) (∑ i ∈ upward m G, mult i) ≤
        (G.biUnion (fun i ↦ menu L W (m i))).card) :
    ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ i ∈ S, mult i) ≤ (S.biUnion (fun i ↦ menu L W (m i))).card := by
  intro S hs
  obtain ⟨G,hGS,hg,ha,hgen⟩ := generators m hm hinj S hs
  have hsub : S ⊆ upward m G := fun i hi ↦ mem_filter.mpr ⟨mem_univ _,hgen i hi⟩
  have hle : (∑ i ∈ S, mult i) ≤ ∑ i ∈ upward m G, mult i := sum_le_sum_of_subset hsub
  have hbank : G.biUnion (fun i ↦ menu L W (m i)) ⊆ S.biUnion (fun i ↦ menu L W (m i)) := by
    intro y hy
    obtain ⟨i,hi,hiy⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨i,hGS hi,hiy⟩
  exact (Nat.add_le_add_left (min_le_min le_rfl hle) _).trans
    ((h G hg ha).trans (card_le_card hbank))

/-- A reusable purely numerical interface for the compressed Hall assumption
of ClassifiedRows.cover. Each antichain provides only a natural witness k. -/
theorem numerical (m mult : D → ℕ) (hm : ∀ i, 0 < m i) (hinj : Function.Injective m)
    (L : ℤ) (w W K : ℕ) (hw : w ≤ W)
    (h : ∀ G : Finset D, G.Nonempty → anti m G → ∃ k : ℕ,
      overlaps m w G + (2 + min (K-2) (∑ i ∈ upward m G, mult i) - 1)*(k*(k+1)) <
        2*k*incidences m w G) :
    ∀ S : Finset D, S.Nonempty →
      2 + min (K-2) (∑ i ∈ S, mult i) ≤ (S.biUnion (fun i ↦ menu L W (m i))).card := by
  apply compressed m mult hm hinj L W K
  intro G hg ha
  obtain ⟨k,hk⟩ := h G hg ha
  exact tangent_screen m hm G w W L hw k _ hk

end Erdos708.HallFrontier
