module
public import Erdos708.MomentEuler
public import Erdos708.MomentIdentify
public import Erdos708.DensityActual

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels
noncomputable section
variable {a : ℕ → ℝ} {κ γ : ℝ}

/-- The signed product-clock estimates follow directly from the
floor theorem and the normalization of the first-order product. -/
theorem of_mertens (C : FloorCertificate Real.log γ) (H : Elementary a Real.log)
    (W : Weights a) (hk : 0 < κ) (hk' : Real.log κ = -γ) (hm : MertensLimit κ) :
    EulerData a κ γ := by
  have ht : Truncation a := fun _ hn ↦ DensityTail.actual W hn
  have hi := identify hk hk' hm ht
  refine ⟨W,hk,hk',ht,fun n hn ↦ Cancel.identified_error C H hi hn,?_,?_⟩
  · intro n hn
    have he := C.first_bound H (by exact_mod_cast hn : (250000:ℝ) ≤ n)
    unfold Signed
    linarith only [he]
  · intro n hn
    obtain ⟨hl,hu⟩ := (elementary_signed_bounds C H
      (by exact_mod_cast hn : (250000:ℝ) ≤ n)).2.1
    unfold Primitive
    exact ⟨by linarith only [hl],by linarith only [hu]⟩

end
end Erdos708.ProductClock.Moment
