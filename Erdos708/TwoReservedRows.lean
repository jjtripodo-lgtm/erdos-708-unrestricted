module
public import Erdos708.PendingProduct

@[expose] public section


set_option warningAsError true

namespace Erdos708.TwoReservedRows

open Finset Erdos708.OccupiedSeedCapRepair

/-- Actual distinct sites in a signed interval, not abstract valuation units. -/
def menu (L : ℤ) (W d : ℕ) : Finset ℤ :=
  (signedSites L W).filter (fun x ↦ (d : ℤ) ∣ x)

theorem menu_card_ge_of_mul_le (L : ℤ) (W d n : ℕ) (hd : 0 < d)
    (h : d*n ≤ W) : n ≤ (menu L W d).card := by
  let f : ℕ → ℕ := fun i ↦ d * (i+1)
  have hinj : Function.Injective f := fun _ _ he ↦
    Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd he)
  let A := (Finset.range n).image f
  have hA : ∀ x ∈ A, 0 < x ∧ x ≤ W := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' : i+1 ≤ n := by simpa only [Nat.succ_le_iff] using Finset.mem_range.mp hi
    exact ⟨Nat.mul_pos hd (by omega), (Nat.mul_le_mul_left d hi').trans h⟩
  have hfilter : A.filter (fun x ↦ d ∣ x) = A := by
    refine Finset.filter_true_of_mem ?_
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i+1, rfl⟩
  have hm := signed_multiples_dominate A W W d L hA (le_refl _) hd
  rw [hfilter, Finset.card_image_of_injective _ hinj, Finset.card_range] at hm
  exact hm

private theorem double_of_lt_of_dvd {a b g : ℕ}
    (ha : 0 < a) (hab : a < b) (hga : g ∣ a) (hgb : g ∣ b) :
    2*g ≤ b := by
  obtain ⟨v, hv⟩ := hgb
  have hga' := Nat.le_of_dvd ha hga
  have hv' : 2 ≤ v := by
    by_contra! hsmall
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with he | he <;> simp [he] at hv <;> omega
  simpa only [Nat.mul_comm 2 g] using Nat.le_trans (Nat.mul_le_mul_left g hv') (le_of_eq hv.symm)

/-- The certificate explicitly distinguishes separate payment from a common
first site paying the lcm and a fresh site paying the gcd. This stronger
form does not silently infer per-prime caps from product divisibility. -/
theorem reserve (L : ℤ) (W a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (haW : a ≤ W) (hbW : b ≤ W) (hne : a ≠ b) :
    ∃ x ∈ signedSites L W, ∃ y ∈ signedSites L W, x ≠ y ∧
      (((a : ℤ) ∣ x ∧ (b : ℤ) ∣ y) ∨
        (((a.lcm b : ℕ) : ℤ) ∣ x ∧ ((a.gcd b : ℕ) : ℤ) ∣ y)) := by
  have hma : 1 ≤ (menu L W a).card :=
    menu_card_ge_of_mul_le L W a 1 ha (by simpa using haW)
  have hmb : 1 ≤ (menu L W b).card :=
    menu_card_ge_of_mul_le L W b 1 hb (by simpa using hbW)
  obtain ⟨x, hx⟩ := Finset.one_le_card.mp hma
  obtain ⟨y, hy⟩ := Finset.one_le_card.mp hmb
  obtain ⟨hxs, hxd⟩ := Finset.mem_filter.mp hx
  obtain ⟨hys, hyd⟩ := Finset.mem_filter.mp hy
  by_cases hxy : x = y
  · subst y
    have hga := Nat.gcd_dvd_left a b
    have hgb := Nat.gcd_dvd_right a b
    have h2 : (a.gcd b)*2 ≤ W := by
      have h2' : 2*(a.gcd b) ≤ W := by
        by_cases hlt : a < b
        · exact (double_of_lt_of_dvd ha hlt hga hgb).trans hbW
        · exact (double_of_lt_of_dvd hb (by omega) hgb hga).trans haW
      simpa only [Nat.mul_comm] using h2'
    have hm := menu_card_ge_of_mul_le L W (a.gcd b) 2 (Nat.gcd_pos_of_pos_left b ha) h2
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp (by omega : 1 < (menu L W (a.gcd b)).card)
    have hl : ((a.lcm b : ℕ) : ℤ) ∣ x :=
      Int.natCast_dvd.mpr (Nat.lcm_dvd_iff.mpr ⟨Int.natCast_dvd.mp hxd, Int.natCast_dvd.mp hyd⟩)
    by_cases hxs' : x = s
    · obtain ⟨hts, htd⟩ := Finset.mem_filter.mp ht
      exact ⟨x, hxs, t, hts, by simpa [hxs'] using hst, Or.inr ⟨hl, htd⟩⟩
    · obtain ⟨hss, hsd⟩ := Finset.mem_filter.mp hs
      exact ⟨x, hxs, s, hss, hxs', Or.inr ⟨hl, hsd⟩⟩
  · exact ⟨x, hxs, y, hys, hxy, Or.inl ⟨hxd, hyd⟩⟩

/-- Forgetting the stronger reservation case gives the product certificate. -/
theorem reserve_product (L : ℤ) (W a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (haW : a ≤ W) (hbW : b ≤ W) (hne : a ≠ b) :
    ∃ x ∈ signedSites L W, ∃ y ∈ signedSites L W, x ≠ y ∧
      ((a*b : ℕ) : ℤ) ∣ x*y := by
  obtain ⟨x, hx, y, hy, hxy, h⟩ := reserve L W a b ha hb haW hbW hne
  refine ⟨x, hx, y, hy, hxy, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simpa using mul_dvd_mul h1 h2
  · exact (by exact_mod_cast Nat.lcm_mul_gcd a b : (↑(a.lcm b) : ℤ) * ↑(a.gcd b) = (↑(a*b) : ℤ)) ▸ mul_dvd_mul h1 h2

/-- Every modulus, not just a chosen prime power, sees enough hits on the
reserved pair. This is stronger than divisibility of the two-site product. -/
theorem reserve_layers (L : ℤ) (W a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (haW : a ≤ W) (hbW : b ≤ W) (hne : a ≠ b) :
    ∃ R ⊆ signedSites L W, R.card = 2 ∧
      ∀ d : ℕ, (({a,b} : Finset ℕ).filter (fun z ↦ d ∣ z)).card ≤
        (R.filter (fun y ↦ (d : ℤ) ∣ y)).card := by
  obtain ⟨x, hx, y, hy, hxy, h⟩ := reserve L W a b ha hb haW hbW hne
  refine ⟨{x,y}, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  · simp [hxy]
  · intro d
    by_cases hda : d ∣ a <;> by_cases hdb : d ∣ b
    · have hboth : (d : ℤ) ∣ x ∧ (d : ℤ) ∣ y := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨(Int.natCast_dvd_natCast.mpr hda).trans h1,
            (Int.natCast_dvd_natCast.mpr hdb).trans h2⟩
        · exact ⟨(Int.natCast_dvd_natCast.mpr (hda.trans (Nat.dvd_lcm_left a b))).trans h1,
            (Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd hda hdb)).trans h2⟩
      simp [Finset.filter_insert, Finset.filter_singleton, hda, hdb, hboth.1, hboth.2, hxy, hne]
    · have hdX : (d : ℤ) ∣ x := by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (Int.natCast_dvd_natCast.mpr hda).trans h1
        · exact (Int.natCast_dvd_natCast.mpr (hda.trans (Nat.dvd_lcm_left a b))).trans h1
      have hpos : 1 ≤ (({x,y} : Finset ℤ).filter (fun z ↦ (d : ℤ) ∣ z)).card :=
        Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨by simp, hdX⟩⟩
      simpa [Finset.filter_insert, Finset.filter_singleton, hda, hdb] using hpos
    · have hpos : 1 ≤ (({x,y} : Finset ℤ).filter (fun z ↦ (d : ℤ) ∣ z)).card := by
        apply Finset.one_le_card.mpr
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact ⟨y, Finset.mem_filter.mpr ⟨by simp, (Int.natCast_dvd_natCast.mpr hdb).trans h2⟩⟩
        · exact ⟨x, Finset.mem_filter.mpr ⟨by simp,
            (Int.natCast_dvd_natCast.mpr (hdb.trans (Nat.dvd_lcm_right a b))).trans h1⟩⟩
      simpa [Finset.filter_insert, Finset.filter_singleton, hda, hdb] using hpos
    · simp [Finset.filter_insert, Finset.filter_singleton, hda, hdb]

end Erdos708.TwoReservedRows
