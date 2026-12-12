module
public import Erdos708.DensityGap

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Filter Topology
noncomputable section

namespace DensityTail

def Series : Prop := ∀ x : ℝ, |x| < 1 →
  HasSum (fun k : ℕ => x^(k+1)/(k+1)) (-Real.log (1-x))

theorem estimate (H : Series) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log (Nat.minFac n) else 0)
    (hmass : ∀ M : ℕ, ∑ n ∈ (Ioc 250000 M).filter (fun n ↦ ¬n.Prime),
      a n / n ≤ 16/1000)
    {N : ℕ} (hN : 250000 ≤ N) :
    0 ≤ -Real.log (density N) - (∑ n ∈ Icc 1 N, a n / (n * Real.log n)) ∧
    -Real.log (density N) - (∑ n ∈ Icc 1 N, a n / (n * Real.log n)) ≤ (16/1000)/Real.log N := by
  have hx : ∀ p ∈ (range (N+1)).filter Nat.Prime, |1/(p:ℝ)| < 1 := by
    intro p hp
    have hp' : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    rw [abs_of_nonneg (by positivity)]
    exact (div_lt_iff₀ (by positivity : 0 < (p:ℝ))).mpr (by linarith)
  have hs : Tendsto (fun m ↦ ∑ n ∈ powers N m, term a n)
      atTop (𝓝 (-Real.log (density N))) := by
    rw [density_prod,Real.log_prod (fun p hp ↦ (sub_pos.mpr (abs_lt.mp (hx p hp)).2).ne'),
      ←sum_neg_distrib]
    simp only [sum_eq ha]
    exact tendsto_finsetSum _ fun p hp ↦ (H _ (hx p hp)).tendsto_sum_nat
  have ht := hs.sub_const (∑ n ∈ Icc 1 N, term a n)
  exact isClosed_Icc.mem_of_tendsto ht
    ((eventually_ge_atTop N).mono fun _ hm ↦ gap ha hmass hN hm)

end DensityTail
end
end Erdos708.ProductClock
