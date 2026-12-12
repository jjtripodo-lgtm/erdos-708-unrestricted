module
public import Erdos708.StampCompose
public import Erdos708.FloorComplete
public import Erdos708.StampTrace
public import Erdos708.SlimRealKappa
public import Erdos708.SlimEulerValue

@[expose] public section

set_option warningAsError true
namespace Erdos708.Stamps
open Erdos708.ProductClock Erdos708.ProductClock.Moment Real
open Erdos708.Slim Erdos708.Buchstab Erdos708.FloorKernels ArithmeticFunction

theorem actual {R : ℕ → ℝ}
    (D : RampData vonMangoldt (Real.exp (-eulerMascheroniConstant)) eulerMascheroniConstant R) :
    NumericalInputs (Real.exp (-eulerMascheroniConstant))
      (Signed vonMangoldt eulerMascheroniConstant)
      (trajectory vonMangoldt eulerMascheroniConstant R) :=
  assembled complete_floor D (Real.exp_pos _) (Real.log_exp _) actual_euler_value actual_kappa actual_gamma
    trace rfl final_cell

end Erdos708.Stamps
