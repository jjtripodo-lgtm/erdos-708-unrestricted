module
public import Erdos708.MomentJump
public import Erdos708.MomentEuler
public import Erdos708.MomentRamp
public import Erdos708.MomentMass

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section

variable {a R : ℕ → ℝ} {κ γ : ℝ}

theorem EulerData.leak (P : EulerData a κ γ) (n : ℕ) :
    |Leak a γ n| ≤ 2/1000 := by
  have h0 (m : ℕ) : 0 ≤ a m/m := by
    apply div_nonneg _ (by positivity)
    rw [P.weights]
    split
    · exact Real.log_nonneg (by exact_mod_cast Nat.minFac_pos m)
    · exact le_rfl
  let s := (Ioc 250000 n).filter (fun k ↦ ¬k.Prime)
  have h1 : ∑ k ∈ s, a k/k ≤ 16/1000 := PrimeTail.nonprime_mass P.weights n
  have h2 (k : ℕ) (hk : k ∈ s) : |Jump a γ k| ≤ 12/100 * (a k/k) := by
    have hu := (single_le_sum (f := fun k : ℕ ↦ a k/k) (fun k _ ↦ h0 k) hk).trans h1
    have hm := (mem_Ioc.mp (mem_filter.mp hk).1).1
    obtain ⟨h3,h4⟩ := abs_le.mp (P.small k hm.le)
    unfold Jump
    rw [abs_mul,abs_of_nonneg (h0 k),mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith [h0 k],by linarith [h0 k]⟩) (h0 k)
  have h3 := (abs_sum_le_sum_abs (Jump a γ) s).trans (sum_le_sum h2)
  rw [←mul_sum] at h3
  exact h3.trans (by linarith only [h1])

theorem EulerData.running (P : EulerData a κ γ) (D : RampData a κ γ R)
    {n : ℕ} (hn : 250000 ≤ n) :
    0 ≤ trajectory a γ R n ∧ trajectory a γ R n ≤ 9/100 := by
  rw [trajectory_large a γ R hn]
  unfold Energy
  obtain ⟨h1,h2⟩ := P.bounded n hn
  obtain ⟨h3,h4⟩ := D.energy
  obtain ⟨h5,h6⟩ := D.anchor
  obtain ⟨h7,h8⟩ := abs_le.mp (P.leak n)
  have h9 : (Signed a γ n)^2 ≤ (11/100:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (P.small _ hn) _
  have h10 : (Signed a γ 250000)^2 ≤ (1/1000:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) D.drift _
  constructor
  · linarith only [h2,h3,h5,h8,h10,sq_nonneg (Signed a γ n)]
  · linarith only [h1,h4,h6,h7,h9,sq_nonneg (Signed a γ 250000)]

end
end Erdos708.ProductClock.Moment
