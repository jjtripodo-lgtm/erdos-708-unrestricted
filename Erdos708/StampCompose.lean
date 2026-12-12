module
public import Erdos708.StampCounts
public import Erdos708.MomentActual
public import Erdos708.MomentEndpoint

@[expose] public section


set_option warningAsError true
namespace Erdos708.Stamps
open Erdos708.ProductClock Erdos708.ProductClock.Moment
open Erdos708.Slim Erdos708.Buchstab Erdos708.ElementaryRamp
open Erdos708.FloorKernels ArithmeticFunction
noncomputable section

/-- The certificate simultaneously supplies the prime count, exact
Chebyshev centering and the corrected product-clock schedule. -/
theorem assembled {κ γ : ℝ} {R : ℕ → ℝ} {rs : List Mark} {t : State}
    (C : FloorCertificate Real.log γ) (D : RampData vonMangoldt κ γ R)
    (hk : 0 < κ) (hk' : Real.log κ = -γ) (hc : EulerValue κ)
    (hn : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) (hg : 57/100 ≤ γ ∧ γ ≤ 58/100)
    (H : run Stamps.initial rs = (t,true)) (ht : t.size = 22191) (hf : covers t limit = true) :
    NumericalInputs κ (Signed vonMangoldt γ) (trajectory vonMangoldt γ R) where
  logs := fun _ h h' ↦ actual_log_bounds h h'
  euler := hc
  normalize := hn
  counts := counts_of_trace C hg H ht hf
  schedule := actual_schedule C mangoldt_mass (by linarith only [hg.1]) hk hk' hc D

end
end Erdos708.Stamps
