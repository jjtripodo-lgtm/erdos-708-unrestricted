module
public import Erdos708.PairSlimLinear

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {N p r : ℕ} {x y B w : ℝ} {L : ℝ → ℝ}


def poly (t : ℝ) := t - t^2/2 + t^3/3

theorem poly_mono (hle : x ≤ y) : poly x ≤ poly y := by
  have h : 0 ≤ (y-x)*((x-1/2)^2 + (x-1/2)*(y-1/2) + (y-1/2)^2 + 9/4) :=
    mul_nonneg (by linarith) (by
      nlinarith [sq_nonneg (x+y-1),sq_nonneg (x-1/2),sq_nonneg (y-1/2)])
  unfold poly
  linarith only [h]

theorem LogRules.mesh (D : LogRules L) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    L (1+n*d) ≤ poly (n*d) + n*d^2/2 := by
  induction n with
  | zero =>
    have h := D.mul (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
    rw [mul_one] at h
    norm_num [poly]
    linarith
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    let u := (n:ℝ)*d
    have hu : 0 ≤ u := by unfold u; positivity
    have ht := D.tangent (by positivity : 0 < 1+u) (by positivity : 0 < 1+(u+d))
    have he : (1+(u+d))/(1+u) - 1 ≤ d*(1-u+u^2) := by
      rw [sub_le_iff_le_add,div_le_iff₀ (by positivity : 0 < 1+u)]
      linarith only [show 0 ≤ d*u^3 by positivity]
    change L (1+(u+d)) ≤ poly (u+d) + ((n:ℝ)+1)*d^2/2
    change L (1+u) ≤ poly u + n*d^2/2 at ih
    unfold poly at *
    linarith only [ih,ht,he,show 0 ≤ u*d^2 by positivity,show 0 ≤ d^3 by positivity]

theorem LogRules.cubic (D : LogRules L) (hx : 0 ≤ x) : L (1+x) ≤ poly x := by
  by_contra! hn
  let z := L (1+x) - poly x
  have hz : 0 < z := sub_pos.mpr hn
  obtain ⟨n,h⟩ := exists_nat_gt (x^2/z)
  have hn0 : (0:ℝ)<n := lt_of_le_of_lt (by positivity) h
  have hm := D.mesh (div_nonneg hx hn0.le) n
  rw [mul_div_cancel₀ _ hn0.ne',show (n:ℝ)*(x/n)^2/2 = x^2/(2*n) by field_simp] at hm
  have hlt : x^2/(2*n) < z := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<2*n)]
    linarith [(div_lt_iff₀ hz).mp h,mul_pos hz hn0]
  unfold z at hlt
  linarith


end
end Erdos708.ProductClock

