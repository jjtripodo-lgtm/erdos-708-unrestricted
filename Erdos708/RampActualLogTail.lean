module
public import Erdos708.RampLogTail
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section


set_option warningAsError true
namespace Erdos708.ElementaryRamp
open Finset
open Real

private theorem increment_bounds {r : ℝ} (hr : 0 ≤ r) :
    r/(1+r) ≤ log (1+r) ∧ r-r^2/2 ≤ log (1+r) ∧
    log (1+r) ≤ r-r^2/2+r^3/3 ∧ log (1+r) ≤ r := by
  have hp : 0 < 1+r := by linarith
  have ht : 0 < 2+r := by linarith
  have h1 := Real.log_le_sub_one_of_pos hp
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp)
  rw [Real.log_div one_ne_zero hp.ne', Real.log_one, zero_sub] at h2
  have hdiv : 1-1/(1+r) = r/(1+r) := by field_simp [hp.ne']; ring
  let z := r/(2+r)
  have hz0 : 0 ≤ z := div_nonneg hr ht.le
  have hz1 : z < 1 := (div_lt_iff₀ ht).mpr (by linarith)
  have hz2 : 0 < 1-z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz1.le) (add_nonneg (show 0≤(1:ℝ) by norm_num) hz0)]
  have heq : (1+z)/(1-z) = 1+r := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).mpr
    dsimp [z]
    field_simp [ht.ne']
    ring
  have ha := Real.sum_range_le_log_div hz0 hz1 1
  have hb := Real.log_div_le_sum_range_add hz0 hz1 2
  rw [heq] at ha hb
  norm_num [sum_range_succ] at ha hb
  have hlam : r-r^2/2 ≤ 2*z := by
    have h : 2*z - (r-r^2/2) = r^3/(2*(2+r)) := by
      dsimp [z]
      field_simp [ht.ne']
      ring
    have hn : 0 ≤ r^3/(2*(2+r)) := div_nonneg (pow_nonneg hr _) (by positivity)
    linarith only [h,hn]
  have hcu :
      2*(z+z^3/3+z^5/(1-z^2)) ≤ r-r^2/2+r^3/3 := by
    have h : (r-r^2/2+r^3/3) - 2*(z+z^3/3+z^5/(1-z^2)) =
        r^4*(12+18*r+11*r^2+2*r^3)/(6*(1+r)*(2+r)^3) := by
      have hz : 1-z^2 = 4*(1+r)/(2+r)^2 := by
        dsimp [z]
        field_simp [ht.ne']
        ring
      rw [hz]
      dsimp [z]
      field_simp [ht.ne',hp.ne']
      ring
    have hn : 0 ≤ r^4*(12+18*r+11*r^2+2*r^3)/(6*(1+r)*(2+r)^3) := by
      apply div_nonneg
      · exact mul_nonneg (pow_nonneg hr _) (by positivity)
      · positivity
    linarith only [h,hn]
  exact ⟨by linarith only [h2,hdiv], by linarith only [ha,hlam],
    by linarith only [hb,hcu],by linarith only [h1]⟩

private theorem log1000_lt7 : log (1000:ℝ) < 7 := by
  have he : (2.7:ℝ) < exp 1 := (by norm_num : (2.7:ℝ) ≤ 2.7182818283).trans_lt Real.exp_one_gt_d9
  have hpow := pow_lt_pow_left₀ he (by norm_num : (0:ℝ)≤2.7) (by decide : (7:ℕ) ≠ 0)
  have hh : (1000:ℝ) < exp 7 := by
    calc
      _ < (2.7:ℝ)^7 := by norm_num
      _ < (exp 1)^7 := hpow
      _ = exp 7 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.log_lt_log (by norm_num : (0:ℝ)<1000) hh
  simpa only [Real.log_exp] using this

noncomputable def fLog (n : ℕ) : ℝ := log n / n
noncomputable def squareLog (n : ℕ) : ℝ := (log n)^2/2
noncomputable def tapeStep (n : ℕ) : ℝ :=
    (fLog n+fLog (n+1))/2 - (squareLog (n+1)-squareLog n)

private theorem one_step (n : ℕ) (hn : 1000 ≤ n) :
    |tapeStep n| ≤ remainderPotential n-remainderPotential ((n+1:ℕ):ℝ) := by
  let x : ℝ := n
  have hx : 1000 ≤ x := by change (1000:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  let r := 1/x
  let a := log x
  let d := log (1+r)
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1/2 := by
    dsimp [r]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  obtain ⟨hd0,hd1,hd2,hd3⟩ := increment_bounds hr0
  have hh := trap_step hr0 hr1 ha0 hd0 hd1 hd2 hd3
  have hmul : x*(1+r) = x+1 := by dsimp [r]; field_simp [hx0.ne']
  have hlog : log (x+1) = a+d := by
    rw [← hmul, Real.log_mul hx0.ne' (by linarith : 1+r ≠ 0)]
  have hf : (a+d)*r/(1+r) = log (x+1)/(x+1) := by
    rw [hlog, ← hmul]
    dsimp [r]
    field_simp [hx0.ne',show 1+1/x ≠ 0 from (show 0 < 1+1/x by positivity).ne']
  have hsame : tapeStep n =
      (a*r+(a+d)*r/(1+r))/2-((a+d)^2-a^2)/2 := by
    unfold tapeStep fLog squareLog
    push_cast
    rw [hf]
    change (log x/x+log (x+1)/(x+1))/2-((log (x+1))^2/2-(log x)^2/2) = _
    rw [hlog]
    dsimp [a,r]
    ring
  have hl := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : (0:ℝ)<1000))
  rw [Real.log_div hx0.ne' (by norm_num : (1000:ℝ) ≠ 0)] at hl
  have hA : a ≤ 7+x/1000 := by dsimp [a]; linarith only [hl,log1000_lt7]
  have hb := remainder_bound (n:=x) (a:=a) (by linarith) hA
  rw [hsame]
  push_cast
  exact hh.trans hb

private theorem tape_telescope (K : ℕ) :
    (∑ j ∈ range K, tapeStep (1000+j)) =
      (∑ j ∈ range K, fLog (1000+j+1))
        - (squareLog (1000+K)-squareLog 1000)
        + (fLog 1000 - fLog (1000+K))/2 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ih, tapeStep]
    ring

/-- Exact analytic enclosure used for the Λ moment at the finite
bridge, replacing 249000 separate logarithm evaluations by one
telescope and two endpoint logs. -/
theorem log_tape (K : ℕ) :
    |(∑ j ∈ range K, fLog (1000+j+1))
        - (squareLog (1000+K)-squareLog 1000)
        + (fLog 1000 - fLog (1000+K))/2| < (3/10^6:ℝ) := by
  rw [← tape_telescope]
  apply tape_error
  intro j _
  have h := one_step (1000+j) (by omega)
  push_cast at h ⊢
  simpa only [add_assoc] using h

end Erdos708.ElementaryRamp
