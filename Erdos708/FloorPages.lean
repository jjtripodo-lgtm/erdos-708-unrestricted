module
public import Erdos708.FloorCheck

@[expose] public section

set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos708.FloorKernels.Block
open Erdos708.Slim Erdos708.ProductClock
private theorem cells2 : span 2 27 check6 = true := by decide +kernel
private theorem cells27 : span 27 52 check6 = true := by decide +kernel
private theorem cells52 : span 52 77 check6 = true := by decide +kernel
private theorem cells77 : span 77 102 check6 = true := by decide +kernel
private theorem cells102 : span 102 127 check6 = true := by decide +kernel
private theorem cells127 : span 127 152 check6 = true := by decide +kernel
private theorem cells152 : span 152 177 check6 = true := by decide +kernel
private theorem cells177 : span 177 202 check6 = true := by decide +kernel
private theorem cells202 : span 202 227 check6 = true := by decide +kernel
private theorem cells227 : span 227 252 check6 = true := by decide +kernel
private theorem cells252 : span 252 277 check6 = true := by decide +kernel
private theorem cells277 : span 277 302 check6 = true := by decide +kernel
private theorem cells302 : span 302 327 check6 = true := by decide +kernel
private theorem cells327 : span 327 352 check6 = true := by decide +kernel
private theorem cells352 : span 352 377 check6 = true := by decide +kernel
private theorem cells377 : span 377 402 check6 = true := by decide +kernel
private theorem cells402 : span 402 427 check6 = true := by decide +kernel
private theorem cells427 : span 427 452 check6 = true := by decide +kernel
private theorem cells452 : span 452 477 check6 = true := by decide +kernel
private theorem cells477 : span 477 502 check6 = true := by decide +kernel
private theorem cells502 : span 502 527 check6 = true := by decide +kernel
private theorem cells527 : span 527 552 check6 = true := by decide +kernel
private theorem cells552 : span 552 577 check6 = true := by decide +kernel
private theorem cells577 : span 577 601 check6 = true := by decide +kernel
theorem check_all (j : ℕ) (hj : 2 ≤ j) (hu : j ≤ 600) : check6 j = true := by
  by_cases h2 : j < 27
  · exact span_elim cells2 (by omega) h2
  by_cases h27 : j < 52
  · exact span_elim cells27 (by omega) h27
  by_cases h52 : j < 77
  · exact span_elim cells52 (by omega) h52
  by_cases h77 : j < 102
  · exact span_elim cells77 (by omega) h77
  by_cases h102 : j < 127
  · exact span_elim cells102 (by omega) h102
  by_cases h127 : j < 152
  · exact span_elim cells127 (by omega) h127
  by_cases h152 : j < 177
  · exact span_elim cells152 (by omega) h152
  by_cases h177 : j < 202
  · exact span_elim cells177 (by omega) h177
  by_cases h202 : j < 227
  · exact span_elim cells202 (by omega) h202
  by_cases h227 : j < 252
  · exact span_elim cells227 (by omega) h227
  by_cases h252 : j < 277
  · exact span_elim cells252 (by omega) h252
  by_cases h277 : j < 302
  · exact span_elim cells277 (by omega) h277
  by_cases h302 : j < 327
  · exact span_elim cells302 (by omega) h302
  by_cases h327 : j < 352
  · exact span_elim cells327 (by omega) h327
  by_cases h352 : j < 377
  · exact span_elim cells352 (by omega) h352
  by_cases h377 : j < 402
  · exact span_elim cells377 (by omega) h377
  by_cases h402 : j < 427
  · exact span_elim cells402 (by omega) h402
  by_cases h427 : j < 452
  · exact span_elim cells427 (by omega) h427
  by_cases h452 : j < 477
  · exact span_elim cells452 (by omega) h452
  by_cases h477 : j < 502
  · exact span_elim cells477 (by omega) h477
  by_cases h502 : j < 527
  · exact span_elim cells502 (by omega) h502
  by_cases h527 : j < 552
  · exact span_elim cells527 (by omega) h527
  by_cases h552 : j < 577
  · exact span_elim cells552 (by omega) h552
  by_cases h577 : j < 601
  · exact span_elim cells577 (by omega) h577
  omega
end Erdos708.FloorKernels.Block
