module
public import Erdos708.SlimTables

@[expose] public section

set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos708.Slim
/-- Two tangent upper bounds for the quadratic payment, evaluated at
the right grid edge; .07875·400·1000 = 31500. -/
def payCell (n : Nat) : Bool :=
  let top := if n < 940 then 1470*(n+1-800) else 1225*(n+1-800)+31500
  decide (1000*n*D1 n + S*top ≤ 1000*n*kl)
theorem pay_pass : span 804 1241 payCell = true := by decide +kernel
end Erdos708.Slim
