module
public import Erdos708.MomentSchedule
public import Erdos708.MomentNormalized
public import Erdos708.MertensMoment

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Erdos708.Buchstab ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section
variable {a R : ℕ → ℝ} {κ γ : ℝ}

theorem elementary_schedule (C : FloorCertificate Real.log γ)
    (H : Elementary a Real.log) (W : Weights a)
    (hg : 0 ≤ γ) (hk : 0 < κ) (hk' : Real.log κ = -γ) (hc : EulerValue κ)
    (D : RampData a κ γ R) :
    Schedule Real.log κ (Signed a γ) (trajectory a γ R) :=
  (of_mertens C H W hk hk' (mertens_limit hc hg W C H)).schedule D

/-- All prime-step transfers including the infinite tail, under the
finite ramp, elementary floor certificate, and Euler normalization. -/
theorem actual_schedule (C : FloorCertificate Real.log γ)
    (hm : MassBound (fun n => Λ n) 1.4)
    (hg : 0 ≤ γ) (hk : 0 < κ) (hk' : Real.log κ = -γ) (hc : EulerValue κ)
    (D : RampData (fun n => Λ n) κ γ R) :
    Schedule Real.log κ (Signed (fun n => Λ n) γ) (trajectory (fun n => Λ n) γ R) :=
  elementary_schedule C (real_elementary (fun _ ↦ vonMangoldt_nonneg)
    (fun _ _ ↦ vonMangoldt_sum) hm) (fun _ ↦ rfl) hg hk hk' hc D

end
end Erdos708.ProductClock.Moment
