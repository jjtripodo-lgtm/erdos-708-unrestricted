module
public import Erdos708.MangoldtPowers

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


open ArithmeticFunction

theorem bounded_stamps {n Y : ℕ} (hn : n ≤ Y) (hY : Y ≤ 250000) (w : ℕ → ℝ) :
    (∑ m ∈ Icc 1 n, vonMangoldt m * w m) =
      ∑ p ∈ primeList Y, ∑ e ∈ Icc 1 18,
        if p^e ≤ n then Real.log p * w (p^e) else 0 := by
  rw [mangoldt_stamps]
  have hs : primeList n ⊆ primeList Y := by
    intro p hp
    exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl hn (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  refine Eq.trans ?_ (sum_subset hs ?_)
  · refine sum_congr rfl ?_
    intro p hp
    have hpr := (mem_filter.mp hp).2
    have hnp : n ≠ 0 := Nat.ne_of_gt (hpr.pos.trans_le (mem_Icc.mp (mem_filter.mp hp).1).2)
    have hl : p.log n < 18 := by
      apply Nat.log_lt_of_lt_pow hnp
      exact lt_of_lt_of_le (show n < 2^18 by omega) (Nat.pow_le_pow_left hpr.two_le _)
    rw [←sum_filter]
    have he : Icc 1 (p.log n) = (Icc 1 18).filter (fun e ↦ p ^ e ≤ n) := by
      ext e
      simp only [mem_Icc,mem_filter]
      constructor
      · rintro ⟨he,hu⟩
        exact ⟨⟨he,hu.trans hl.le⟩,Nat.pow_le_of_le_log hnp hu⟩
      exact fun h ↦ ⟨h.1.1,Nat.le_log_of_pow_le hpr.one_lt h.2⟩
    rw [he]
  intro p hp hpn
  have hpr := (mem_filter.mp hp).2
  apply sum_eq_zero
  intro e he
  apply ite_eq_right
  intro h
  have hle := Nat.le_of_dvd (pow_pos hpr.pos e)
    (dvd_pow_self p (Nat.ne_of_gt (mem_Icc.mp he).1))
  exact hpn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,hle.trans h⟩,hpr⟩)


end
end Erdos708.FloorKernels

