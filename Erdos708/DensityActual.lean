module
public import Erdos708.DensitySeries
public import Erdos708.MomentMass
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.DensityTail
open Finset

theorem actual_series : Series := fun _ h ↦ Real.hasSum_pow_div_log_of_abs_lt_one h

theorem actual {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log (Nat.minFac n) else 0)
    {N : ℕ} (hN : 250000 ≤ N) :
    0 ≤ -Real.log (density N) - (∑ n ∈ Icc 1 N, a n / (n * Real.log n)) ∧
    -Real.log (density N) - (∑ n ∈ Icc 1 N, a n / (n * Real.log n)) ≤ (16/1000)/Real.log N :=
  estimate actual_series ha (PrimeTail.nonprime_mass ha) hN

end Erdos708.ProductClock.DensityTail
