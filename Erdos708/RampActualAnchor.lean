module
public import Erdos708.RampLogCertificate
public import Erdos708.RampActualLogTail
public import Erdos708.RampAnchorBounds
public import Erdos708.RampStampIntegral
public import Erdos708.RampGammaEstimate
public import Erdos708.FloorBundle
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section


set_option warningAsError true
namespace Erdos708.ElementaryRamp
open Finset ArithmeticFunction FloorKernels
noncomputable section

private theorem Yrows : rows (limit:ℝ) = Icc 1 limit := by
  simp [rows]

private theorem tape_Y :
    |(∑ n ∈ Icc 1 limit, Real.log n/(n:ℝ)) -
      (∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)) -
      ((Real.log limit)^2-(Real.log (1000:ℝ))^2)/2 +
      (Real.log (1000:ℝ)/1000 - Real.log limit/(limit:ℝ))/2| ≤ 0.000003 := by
  have hh := (log_tape 249000).le
  have hshift : (∑ j ∈ range 249000, fLog (1000+j+1)) =
      ∑ n ∈ Ico (1001:ℕ) 250001, Real.log n/(n:ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    rw [show 250001 - 1001 = 249000 by omega]
    apply sum_congr rfl
    intro j _
    have he : 1000+j+1 = 1001+j := by omega
    rw [he,fLog]
  rw [hshift] at hh
  norm_num [squareLog,fLog] at hh
  have hd : Disjoint (Icc 1 (1000:ℕ)) (Ico (1001:ℕ) 250001) := by
    rw [disjoint_left]
    intro j h₁ h₂
    have hh₁ := mem_Icc.mp h₁
    have hh₂ := mem_Ico.mp h₂
    omega
  have hSplit : Icc 1 limit = Icc 1 (1000:ℕ) ∪ Ico (1001:ℕ) 250001 := by
    ext j
    simp only [mem_Icc,mem_Ico,mem_union,limit]
    omega
  rw [hSplit,sum_union hd]
  change |(∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)) +
      (∑ n ∈ Ico (1001:ℕ) 250001, Real.log n/(n:ℝ)) -
        (∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)) -
        ((Real.log (250000:ℝ))^2-(Real.log (1000:ℝ))^2)/2 +
        (Real.log (1000:ℝ)/1000 - Real.log (250000:ℝ)/250000)/2| ≤ 0.000003
  rw [add_sub_cancel_left]
  rw [sub_div]
  rw [show (0.000003:ℝ) = 3/1000000 by norm_num]
  exact hh

private theorem stamp_logs : StampLogs :=
  fun p hp hY ↦ ⟨actual_log_enclosure.lower p hp hY,actual_log_enclosure.upper p hp hY⟩

/-- Discharge both exact finite elementary anchors at 250,000.
No estimate for the primes is a hypothesis of this theorem. -/
theorem actual_anchor {γ : ℝ} (hγ : 0.57721558 ≤ γ ∧ γ ≤ 0.57721659) :
    |E vonMangoldt limit (Real.log limit) γ| ≤ 0.001 ∧
      -0.262 ≤ tail Real.log limit -
        F vonMangoldt (fun n : ℕ ↦ Real.log n) limit (Real.log limit) γ ∧
      tail Real.log limit -
        F vonMangoldt (fun n : ℕ ↦ Real.log n) limit (Real.log limit) γ ≤ -0.259 := by
  have hh := ramp_stamps stamp_logs (join all_checked linked).2.1 (join all_checked linked).2.2
    (congrArg Prod.fst tape_state)
  let s : ℝ := ∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)
  let t : ℝ := ∑ n ∈ Icc 1 limit, Real.log n/(n:ℝ)
  let r : ℝ := ∑ n ∈ Icc 1 limit, vonMangoldt n/(n:ℝ)
  let d : ℝ := ∑ n ∈ Icc 1 limit, vonMangoldt n/(n:ℝ)*(Real.log limit-Real.log n)
  change (finish.rlo:ℝ) ≤ scale*r ∧ scale*r ≤ finish.rhi ∧
    (finish.dlo:ℝ) ≤ scale*d ∧ scale*d ≤ finish.dhi at hh
  obtain ⟨hr0,hr1,hd0,hd1⟩ := hh
  norm_num [finish,scale,Erdos708.Slim.S] at hr0 hr1 hd0 hd1
  have hr : 11.8524818979 ≤ r ∧ r ≤ 11.8524818980 := by
    constructor <;> linarith only [hr0,hr1]
  have hd : 70.2559224613 ≤ d ∧ d ≤ 70.2559224619 := by
    constructor <;> linarith only [hd0,hd1]
  have h := anchor_numbers (s:=s) (t:=t) (r:=r) (d:=d) ordinary_sum_1000
    logY_digits log1000_digits hγ hr hd tape_Y
  constructor
  · unfold E
    rw [Yrows]
    simpa only [r,limit,Nat.cast_ofNat] using h.1
  · have hf : tail Real.log limit -
        F vonMangoldt (fun n : ℕ ↦ Real.log n) limit (Real.log limit)
          γ = t-d-γ*(Real.log limit) := by
      unfold tail F t d
      rw [Yrows]
      ring
    rw [hf]
    exact h.2

end
end Erdos708.ElementaryRamp
