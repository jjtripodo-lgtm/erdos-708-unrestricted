module
public import Erdos708.SlimTables

@[expose] public section

set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos708.Slim

/-- Each cell lower endpoint pays the affine upper demand at its right
endpoint. The first four cells are handled by the analytic slope at 2. -/
def shortCell (n : Nat) : Bool :=
  let top := if n < 1200 then 138 * (n+1-800)
    else 138 * 400 + 90 * (n+1-1200)
  decide (100*n*D1 n + S*top ≤ 100*n*kl)

theorem terminal_pass : span 804 1321 shortCell = true ∧
    1000*3*(D1 1200 + A1 1200) ≤ 615*S ∧ 100*kh ≤ 57*S := by
  decide +kernel

end Erdos708.Slim
