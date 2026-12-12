module
public import Erdos708.FloorCancel

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

namespace Cancel
theorem identified_error {a : ℕ → ℝ} {γ : ℝ}
    (C : FloorCertificate Real.log γ) (H : Elementary a Real.log)
    (h : Identified a γ) {n : ℕ} (hn : 250000 ≤ n) :
    |Real.log n * ((∑ k ∈ Icc 1 n, a k/((k:ℝ)*Real.log k)) - Real.log (Real.log n) - γ)
      - E a n (Real.log n) γ| ≤ 0.061/Real.log n := by
  let η := tail Real.log 250000
  have hw : Within a γ (η+0.231) (η+0.292) := by
    intro X hx
    obtain ⟨hl,hu⟩ := (elementary_signed_bounds C H hx).2.1
    unfold η
    constructor <;> linarith
  have he (m : ℕ) (hm : 250000 ≤ m) : |E a m (Real.log m) γ| ≤ 0.11 :=
    C.first_bound H (by exact_mod_cast hm)
  have H' := cancellation hw h he hn
  rw [show η+0.292-(η+0.231) = 0.061 by ring] at H'
  exact H'
end Cancel
end
end Erdos708.FloorKernels
