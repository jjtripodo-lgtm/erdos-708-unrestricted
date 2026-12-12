module
public import Erdos708.MomentTransfer
public import Erdos708.MomentNear
public import Erdos708.MomentTailControls

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
theorem Step.transfer_of_grid {K q a b p x : ℝ} {g f : ℝ → ℝ}
    (H : Step K q a b p x) (P : Delay g f) (B : GridBounds g f) :
    transfer g f K (line K q b a) a b p x := by
  apply H.propagate P
  intro i t ht
  rcases lt_or_ge t 9 with hs|hs
  · exact controls_near P B i t ht hs
  · exact far_controls P B i hs
end Erdos708.ProductClock.Moment
