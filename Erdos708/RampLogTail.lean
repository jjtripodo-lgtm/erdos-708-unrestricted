module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


set_option warningAsError true
namespace Erdos708.ElementaryRamp
open Finset

/-- A discrete log-square trapezoid estimate. Supply d=log(1+r) and
a=log n. This only needs the elementary alternating Taylor bounds
and d≥r/(1+r), not integral differentiation or Euler summation. -/
theorem trap_step {r a d : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (ha : 0 ≤ a)
    (hd0 : r/(1+r) ≤ d) (hd1 : r-r^2/2 ≤ d)
    (hd2 : d ≤ r-r^2/2+r^3/3) (hd3 : d ≤ r) :
    |(a*r+(a+d)*r/(1+r))/2 - ((a+d)^2-a^2)/2| ≤ (a+1)*r^3/2 := by
  have hp : 0 < 1+r := by linarith
  have hde : 0 ≤ d := (div_nonneg hr hp.le).trans hd0
  let coeff := (r+r/(1+r))/2-d
  have hcoeff_eq : (r+r/(1+r))/2 = r-r^2/2+r^3/(2*(1+r)) := by
    field_simp [hp.ne']
    ring
  have hcoeff_lo : 0 ≤ coeff := by
    dsimp [coeff]
    rw [hcoeff_eq]
    have h : r^3/3 ≤ r^3/(2*(1+r)) :=
      div_le_div_of_nonneg_left (pow_nonneg hr _) (by positivity) (by linarith)
    linarith only [hd2,h]
  have hcoeff_hi : coeff ≤ r^3/2 := by
    dsimp [coeff]
    rw [hcoeff_eq]
    have h : r^3/(2*(1+r)) ≤ r^3/2 :=
      div_le_div_of_nonneg_left (pow_nonneg hr _) (by norm_num) (by linarith)
    linarith only [hd1,h]
  have he : r-r/(1+r) = r^2/(1+r) := by field_simp [hp.ne']; ring
  have he' : r^2/(1+r) ≤ r^2 := by
    simpa only [div_one] using
      div_le_div_of_nonneg_left (sq_nonneg r) (by norm_num : (0:ℝ)<1) (by linarith : 1≤1+r)
  have hf : d-r/(1+r) ≤ r^2 := by linarith only [hd3,he,he']
  have hlo : 0 ≤ a*coeff := mul_nonneg ha hcoeff_lo
  have hhi : a*coeff ≤ a*(r^3/2) := mul_le_mul_of_nonneg_left hcoeff_hi ha
  have hprod : d*(d-r/(1+r)) ≤ r^3 := by
    have hz : 0 ≤ d-r/(1+r) := sub_nonneg.mpr hd0
    nlinarith only [mul_le_mul hd3 hf hz hr]
  have hprod0 : 0 ≤ d*(d-r/(1+r)) := mul_nonneg hde (sub_nonneg.mpr hd0)
  have heq : (a*r+(a+d)*r/(1+r))/2 - ((a+d)^2-a^2)/2 =
      a*coeff-d*(d-r/(1+r))/2 := by
    dsimp [coeff]
    ring
  rw [heq,abs_le]
  constructor <;> nlinarith only [hlo,hhi,hprod,hprod0,mul_nonneg ha (pow_nonneg hr 3),pow_nonneg hr 3]

noncomputable def remainderPotential (n : ℝ) := 2/(n-1)^2 + 1/(2000*(n-1))

/-- A rational telescoping majorant for the log-square tape. -/
theorem remainder_bound {n a : ℝ} (hn : 2 ≤ n) (ha : a ≤ 7+n/1000) :
    (a+1)*(1/n)^3/2 ≤ remainderPotential n - remainderPotential (n+1) := by
  have hn0 : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have h1x : (1:ℝ)/n^2 ≤ 1/(n*(n-1)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hn0 hm)
    nlinarith only [hn0]
  have h1 : (1:ℝ)/n^2 ≤ 1/(n-1)-1/n := by
    convert h1x using 1
    field_simp [hn0.ne',hm.ne']
    ring
  have h2x : (2:ℝ)/n^3 ≤ (2*n-1)/(n^2*(n-1)^2) := by
    apply (div_le_div_iff₀ (pow_pos hn0 _) (mul_pos (pow_pos hn0 _) (pow_pos hm _))).mpr
    have hp : 2*(n-1)^2 ≤ (2*n-1)*n := by nlinarith only [hn]
    have hg := mul_le_mul_of_nonneg_right hp (sq_nonneg n)
    nlinarith only [hg]
  have h2 : (2:ℝ)/n^3 ≤ 1/(n-1)^2-1/n^2 := by
    convert h2x using 1
    field_simp [hn0.ne',hm.ne']
    ring
  have hr : 0 ≤ (1/n)^3/2 := by positivity
  have hu := mul_le_mul_of_nonneg_right (show a+1 ≤ 8+n/1000 by linarith only [ha]) hr
  have he : (8+n/1000)*(1/n)^3/2 = 4/n^3 + 1/(2000*n^2) := by
    field_simp [hn0.ne']
    ring
  rw [← mul_div_assoc, ← mul_div_assoc, he] at hu
  refine hu.trans ?_
  unfold remainderPotential
  rw [show n+1-1=n by ring]
  have h₁ := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤1/2000)
  have h₂ := mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤2)
  rw [mul_sub,
    show (1/2000:ℝ)*(1/n^2) = 1/(2000*n^2) by rw [div_mul_div_comm, one_mul],
    show (1/2000:ℝ)*(1/(n-1)) = 1/(2000*(n-1)) by rw [div_mul_div_comm, one_mul],
    show (1/2000:ℝ)*(1/n) = 1/(2000*n) by rw [div_mul_div_comm, one_mul]] at h₁
  rw [mul_sub,
    show (2:ℝ)*(2/n^3) = 4/n^3 by ring,
    show (2:ℝ)*(1/(n-1)^2) = 2/(n-1)^2 by ring,
    show (2:ℝ)*(1/n^2) = 2/n^2 by ring] at h₂
  exact (add_le_add h₂ h₁).trans_eq (by ring)


/-- The error bound for every scaled tape starting at 1000. The input
interval errors are discharged by trap_step and remainder_bound. -/
theorem tape_error (e : ℕ → ℝ) (K : ℕ)
    (h : ∀ j < K, |e j| ≤ remainderPotential (1000+(j:ℝ)) -
      remainderPotential (1000+(j+1:ℕ))) :
    |∑ j ∈ range K, e j| < (3/10^6:ℝ) := by
  have hb : ∀ m ≤ K, |∑ j ∈ range m, e j| ≤
      remainderPotential 1000 - remainderPotential (1000+(m:ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      have hsum := abs_add_le (∑ j ∈ range m, e j) (e m)
      have ho := ih (by omega)
      have hp := h m (by omega)
      push_cast at hp ⊢
      linarith only [hsum,ho,hp]
  have hf : 0 ≤ remainderPotential (1000+(K:ℝ)) := by
    unfold remainderPotential
    have hm : 0 ≤ (1000:ℝ)+(K:ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    exact add_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
      (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hm))
  have hi := hb K le_rfl
  have hc : remainderPotential 1000 < (3/10^6:ℝ) := by norm_num [remainderPotential]
  linarith only [hi,hf,hc]


end Erdos708.ElementaryRamp
