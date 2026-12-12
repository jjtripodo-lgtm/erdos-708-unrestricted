module
public import Erdos708.FloorWitness

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

namespace Block
open Erdos708.Slim

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Eplus_gate : scalarGate Eplus (1) 1000000000000 4686933253663 (-494321948147) 18337689898068 = true := by decide +kernel
theorem Eminus_gate : scalarGate Eminus (-1) 1000000000000 2690690868253 (651825457100) 12500987826660 = true := by decide +kernel
theorem Fplus_gate : scalarGate Fplus (1) 577215664900 631742245028 (-250181249724) 4195342745647 = true := by decide +kernel
theorem Fminus_gate : scalarGate Fminus (-1) 577215664900 581908346524 (284142834114) 6254920723184 = true := by decide +kernel
theorem Pplus_gate : scalarGate Pplus (1) 0 3566690485038 (1058338570310) 13232473160885 = true := by decide +kernel
theorem Pminus_gate : scalarGate Pminus (-1) 0 4289930936417 (-932322747028) 9929708426815 = true := by decide +kernel
end Block
end
end Erdos708.FloorKernels

