module
public import Erdos708.FloorIdentify
public import Erdos708.MomentHigh
public import Erdos708.ClockSieve

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section

def Signed (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) := E a n (Real.log n) γ
def Primitive (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :=
  F a (fun k ↦ Real.log k) n (Real.log n) γ

def Weights (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, a n = if IsPrimePow n then Real.log n.minFac else 0

def Truncation (a : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 250000 ≤ N →
    0 ≤ -Real.log (density N) - Cancel.A a N ∧
    -Real.log (density N) - Cancel.A a N ≤ (16/1000)/Real.log N

theorem log_floor {p : ℝ} (hp : 250000 ≤ p) : 122/10 ≤ Real.log p := by
  have h1 : (40/39:ℝ)^488 ≤ p := by
    rw [show (488:ℕ) = 61*8 by decide,pow_mul]
    exact (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤(40/39)^61)
      (by norm_num : (40/39:ℝ)^61 ≤ 47/10) 8).trans ((by norm_num : (47/10:ℝ)^8 ≤ 250000).trans hp)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<39/40)
  rw [show (39/40:ℝ)=(40/39)⁻¹ by norm_num,Real.log_inv] at h3
  push_cast at h2
  linarith only [h2,h3]

theorem log_square {p : ℝ} (hp : 250000 ≤ p) : (Real.log p)^2 ≤ 2/100*p := by
  have hp' : 0 < p := by linarith
  have hx : 0 < Real.log p/13 := by linarith [log_floor hp]
  by_contra! h
  have h1 : p ≤ 250000*(Real.log p/13)^2 := by linarith
  have h2 := Real.log_le_log hp' h1
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h2
  push_cast at h2
  have h3 : Real.log p ≤ 13 := by linarith only [h2,cap_real,Real.log_le_sub_one_of_pos hx]
  nlinarith only [log_floor hp,hp,h3,h]

theorem weighted_prime {a : ℕ → ℝ} (ha : Weights a) {p : ℕ} (hp : p.Prime) :
    a p = Real.log p := by
  rw [ha,ite_eq_left hp.prime.isPrimePow,hp.minFac_eq]

theorem log_offset {κ γ x : ℝ} (hκ : 0 < κ) (hk : Real.log κ = -γ)
    (n : ℕ) (hx : 0 < x) :
    Real.log ((1/(density n / κ))/x) = -Real.log (density n) - Real.log x - γ := by
  have hd := density_pos n
  rw [Real.log_div (by positivity) hx.ne',Real.log_div (by norm_num) (by positivity),
    Real.log_div hd.ne' hκ.ne',Real.log_one,hk]
  ring

theorem lower_offset {x b e : ℝ} (hx : 0 < x) (hb : 0 < b)
    (hl : e ≤ x*Real.log ((1/b)/x)) : e ≤ 1/b-x := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity : 0 < (1/b)/x)) hx.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne'] at h
  linarith

theorem upper_offset {x a e : ℝ} (hx : 122/10 ≤ x) (ha : 0 < a)
    (he : |e| ≤ 11/100)
    (hu : x*Real.log ((1/a)/x) ≤ e+16/1000+61/1000/x) :
    1/a-x ≤ e+25/1000 := by
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((1/a)/x)⁻¹)
  rw [Real.log_inv,inv_div] at h1
  have h2 : 61/1000/x ≤ 5/1000 := (div_le_iff₀ hx0).mpr (by linarith)
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hx0.le)
    (show 0 ≤ 1/a by positivity)
  have h4 := mul_le_mul_of_nonneg_right hu (show 0 ≤ 1/a by positivity)
  have hh : x * (x/(1/a)-1) * (1/a) = x*(x-1/a) := by field_simp
  rw [hh] at h3
  have h5 : x*(1/a-x) ≤ (e+21/1000)*(1/a) := by
    linarith only [h3,h4,mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1/a by positivity)]
  have he' := abs_le.mp he
  by_contra! h
  have h6 := mul_lt_mul_of_pos_left h (show 0 < x-(e+21/1000) by linarith [he'.2])
  have h8 := mul_nonneg (show 0 ≤ 11/100-e by linarith [he'.2])
    (show 0 ≤ e+11/100 by linarith [he'.1])
  linarith only [h5,h6,h8,hx,he'.2]

end
end Erdos708.ProductClock.Moment
