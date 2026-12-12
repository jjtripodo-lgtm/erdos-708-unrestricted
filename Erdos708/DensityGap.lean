module
public import Erdos708.DensityPowers

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Filter Topology
noncomputable section
namespace DensityTail
variable {N m n p : ℕ} {a : ℕ → ℝ}
variable (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log (Nat.minFac n) else 0)
variable (hmass : ∀ M : ℕ, ∑ n ∈ (Ioc 250000 M).filter (fun n ↦ ¬n.Prime),
  a n / n ≤ 16/1000)
include ha hmass

theorem gap (hN : 250000 ≤ N) (hm : N ≤ m) :
    ∑ n ∈ powers N m, term a n - ∑ n ∈ Icc 1 N, term a n ∈
      Set.Icc (0:ℝ) ((16/1000)/Real.log N) := by
  let s := powers N m \ Icc 1 N
  have he : ∑ n ∈ powers N m, term a n - ∑ n ∈ Icc 1 N, term a n =
      ∑ n ∈ s, term a n := by
    have hfull : ∑ n ∈ powers N m ∩ Icc 1 N, term a n = ∑ n ∈ Icc 1 N, term a n := by
      refine sum_subset inter_subset_right fun n hn hnot ↦ ?_
      have hf : ¬IsPrimePow n := fun hp ↦ hnot (mem_inter.mpr
        ⟨covers hm (mem_Icc.mp hn).2 hp, hn⟩)
      simp [term,ha,hf]
    rw [←hfull,←sum_sdiff (inter_subset_left : powers N m ∩ Icc 1 N ⊆ powers N m)]
    have hs : powers N m \ (powers N m ∩ Icc 1 N) = s := by
      ext n
      simp [s]
    rw [hs,add_sub_cancel_right]
  rw [he]
  have hs : ∀ n ∈ s, N < n ∧ n ≤ N^m ∧ ¬ n.Prime := fun n hn ↦
    outside (mem_sdiff.mp hn).1 (mem_sdiff.mp hn).2
  constructor
  · exact sum_nonneg fun n hn ↦ nonneg_term ha (by have := (hs n hn).1;omega)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  calc
    _ ≤ ∑ n ∈ s, (a n / n) / Real.log N := by
      apply sum_le_sum
      intro n hn
      have hx := (hs n hn).1
      rw [term,show a n / ((n:ℝ) * Real.log n) = a n / n / Real.log n by ring] 
      exact div_le_div_of_nonneg_left (div_nonneg (nonneg ha n) (by positivity)) hl
        (Real.log_le_log (by positivity) (by exact_mod_cast hx.le))
    _ ≤ _ := by
      rw [show (∑ n ∈ s, a n / n / Real.log N) = (∑ n ∈ s, a n / n) / Real.log N by
        simp only [div_eq_mul_inv,sum_mul]]
      apply div_le_div_of_nonneg_right _ hl.le
      apply le_trans _ (hmass (N^m))
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hl,hu,hp⟩ := hs n hn
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hN.trans_lt hl,hu⟩,hp⟩
      · exact fun n _ _ ↦ div_nonneg (nonneg ha n) (by positivity)

end DensityTail
end
end Erdos708.ProductClock
