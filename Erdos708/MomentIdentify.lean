module
public import Erdos708.MomentOffset

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section

def MertensLimit (κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |density n * Real.log n - κ| ≤ ε

theorem log_stable {y κ ε : ℝ} (hk : 0 < κ) (he : 0 < ε)
    (hy : |y-κ| ≤ min (κ/2) (κ*ε/4)) :
    |Real.log y - Real.log κ| ≤ ε/2 := by
  obtain ⟨h1,h2⟩ := le_min_iff.mp hy
  have hy' : κ/2 ≤ y := by linarith only [(abs_le.mp h1).1]
  have hp : 0 < y := by linarith
  obtain ⟨h3,h4⟩ := abs_le.mp h2
  apply abs_le.mpr
  constructor
  · have h := real_log_laws.tangent hp hk
    apply le_of_mul_le_mul_left _ hp
    linarith only [h,h3,mul_le_mul_of_nonneg_right hy' he.le]
  · have h := real_log_laws.tangent hk hp
    apply le_of_mul_le_mul_left _ hk
    linarith only [h,h4,mul_pos hk he]

theorem identify {a : ℕ → ℝ} {κ γ : ℝ} (hk : 0 < κ) (heq : Real.log κ = -γ)
    (hm : MertensLimit κ) (ht : Truncation a) : Cancel.Identified a γ := by
  intro ε hε
  obtain ⟨N,hN⟩ := hm (min (κ/2) (κ*ε/4)) (by positivity)
  obtain ⟨m,hm',h1⟩ := Cancel.log_large (1/ε) (max N 250000)
  refine ⟨m,fun n hn ↦ ?_⟩
  have hh := hm'.trans hn
  have hh' : 250000 ≤ n := (le_max_right _ _).trans hh
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have h2 := h1.trans (Real.log_le_log hp (by exact_mod_cast hn : (m:ℝ) ≤ n))
  have hx : 0 < Real.log n := (by positivity : 0 < 1/ε).trans_le h2
  have h3 := log_stable hk hε (hN _ ((le_max_left _ _).trans hh))
  rw [Real.log_mul (density_pos n).ne' hx.ne',heq] at h3
  have h4 : (16/1000)/Real.log n ≤ ε/2 :=
    (div_le_iff₀ hx).mpr (by linarith only [(div_le_iff₀ hε).mp h2])
  obtain ⟨h5,h6⟩ := ht _ hh'
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h3).2,h4,h6],
    by linarith only [(abs_le.mp h3).1,h5,hε]⟩

end
end Erdos708.ProductClock.Moment
