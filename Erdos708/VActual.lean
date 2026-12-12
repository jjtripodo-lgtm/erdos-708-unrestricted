module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Erdos708.VMarks

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}


/-- Real logarithm specialization. The finite log enclosures are
only used for log(3) and the numeric thresholds in Marks. -/
theorem LocalLogs.real (A : LocalLogs Real.log) : LogRules Real.log where
  pos := fun _ h ↦ Real.log_pos h
  mono := fun hx h ↦ Real.log_le_log hx h
  mul := fun hx hy ↦ Real.log_mul hx.ne' hy.ne'
  tangent := by
    intro x y hx hy
    rw [←Real.log_div hy.ne' hx.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy hx)
  three := A.three
  root := fun N h ↦ ⟨Real.sqrt N,Real.sqrt_pos.mpr h,Real.mul_self_sqrt h.le⟩

theorem LocalLogs.real_marks (A : LocalLogs Real.log) : Marks Real.log :=
  A.marks A.real


end
end Erdos708.ProductClock.Recip

