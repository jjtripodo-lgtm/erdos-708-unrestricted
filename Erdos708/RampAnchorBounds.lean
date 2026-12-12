module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section


set_option warningAsError true
namespace Erdos708.ElementaryRamp

/-- Arithmetic closure of the finite anchor after adding the discrete
logarithmic tape and normalized von Mangoldt sums. These deliberately
loose decimal endpoints are directed rational inequalities. -/
theorem anchor_numbers {s t y z γ r d : ℝ}
    (hs : 23.78917903 ≤ s ∧ s ≤ 23.78917904)
    (hy : 12.4292161968 ≤ y ∧ y ≤ 12.429216197)
    (hz : 6.9077552789 ≤ z ∧ z ≤ 6.9077552790)
    (hg : 0.57721558 ≤ γ ∧ γ ≤ 0.57721659)
    (hr : 11.8524818979 ≤ r ∧ r ≤ 11.8524818980)
    (hd : 70.2559224613 ≤ d ∧ d ≤ 70.2559224619)
    (ht : |t-s-(y^2-z^2)/2+(z/1000-y/250000)/2| ≤ 0.000003) :
    |r-y+γ| ≤ 0.001 ∧
      -0.262 ≤ t-d-γ*y ∧ t-d-γ*y ≤ -0.259 := by
  have hY0 : 0 ≤ y := by linarith only [hy.1]
  have hZ0 : 0 ≤ z := by linarith only [hz.1]
  have hG0 : 0 ≤ γ := by linarith only [hg.1]
  have hYY0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12.4292161968) hy.1 2
  have hYY1 := pow_le_pow_left₀ hY0 hy.2 2
  have hZZ0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6.9077552789) hz.1 2
  have hZZ1 := pow_le_pow_left₀ hZ0 hz.2 2
  have hGY0 := mul_le_mul hg.1 hy.1 (by norm_num : (0:ℝ) ≤ 12.4292161968) hG0
  have hGY1 := mul_le_mul hg.2 hy.2 hY0 (by norm_num : (0:ℝ) ≤ 0.57721659)
  rw [abs_le] at ht
  constructor
  · rw [abs_le]
    constructor <;> linarith only [hr.1,hr.2,hy.1,hy.2,hg.1,hg.2]
  constructor <;> nlinarith only [ht.1,ht.2,hs.1,hs.2,hd.1,hd.2,
    hYY0,hYY1,hZZ0,hZZ1,hGY0,hGY1,hy.1,hy.2,hz.1,hz.2]

end Erdos708.ElementaryRamp
