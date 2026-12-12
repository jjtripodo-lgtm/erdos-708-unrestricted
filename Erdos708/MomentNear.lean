module
public import Erdos708.MomentCost
public import Erdos708.MomentRaw

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
noncomputable section

/-- Full signed-moment compensation on all active real cells below 9. -/
theorem controls_near {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    (i : Bool) (t : ℝ) (ht : leftEnd i ≤ t) (hu : t < 9) :
    Controls g f i t := by
  obtain ⟨n,hn,hn',h₁,h₂⟩ := locate ((start_eq i).le.trans ht) hu
  apply controls_of_valid P B hn hn' h₁ h₂
  cases i
  · exact lower_valid n hn hn'
  · exact upper_valid n hn hn'

end
end Erdos708.ProductClock.Moment
