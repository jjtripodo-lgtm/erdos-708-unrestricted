module
public import Erdos708.FloorBundle

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

def density (g : ℝ → ℝ) (x : ℝ) := g x / x
def primitive (g : ℝ → ℝ) (x : ℝ) := (g x)^2/2

namespace LogLaws
variable {g : ℝ → ℝ} (h : LogLaws g)
include h

theorem log_quad {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (hz : y-x ≤ 1) :
    (y-x)*density g y - (1/x-1/y) ≤ primitive g y-primitive g x ∧
      primitive g y-primitive g x ≤ (y-x)*density g x + (1/x-1/y) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy := h.mono hx0 hy
  have hp : 0 ≤ g x := by linarith [h.one,h.mono zero_lt_one hx]
  have hm : 0 ≤ (g y+g x)/2 := by linarith
  have hi : (y-x)/y ≤ g y - g x := by
    apply (div_le_iff₀ hy0).mpr
    linarith [h.tangent hy0 hx0]
  have hj : g y-g x ≤ (y-x)/x := by
    apply (le_div_iff₀ hx0).mpr
    linarith [h.tangent hx0 hy0]
  have hd : 0 ≤ y-x := by linarith
  have hgap : (y-x)/y*((y-x)/x)/2 ≤ 1/x-1/y := by
    field_simp
    nlinarith
  have hgap' : (y-x)/x*((y-x)/x)/2 ≤ 1/x-1/y := by
    have haux : (y-x)*y ≤ 2*x := by nlinarith
    have hc := mul_le_mul_of_nonneg_left haux hd
    field_simp
    linarith
  unfold primitive density
  simp only [div_eq_mul_inv] at hi hj hgap hgap' ⊢
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hj (mul_nonneg hd (inv_nonneg.mpr hy0.le)),
      mul_le_mul_of_nonneg_right hi hm,hgap]
  linarith only [mul_le_mul_of_nonneg_left hj (mul_nonneg hd (inv_nonneg.mpr hx0.le)),
    mul_le_mul_of_nonneg_right hj hm,hgap']

omit h in
theorem tail_step (g : ℝ → ℝ) (n : ℕ) :
    tail g (n+1) - tail g n =
      density g (n+1) - (primitive g (n+1)-primitive g n) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have hfloor : ⌊(n:ℝ)+1⌋₊ = n+1 := by rw [← Nat.cast_succ, Nat.floor_natCast]
  unfold tail density primitive rows
  rw [hfloor, Nat.floor_natCast, he, sum_insert (by simp), Nat.cast_succ]
  ring

theorem tail_nat (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) :
    density g n-density g m-(1/(m:ℝ)-1/(n:ℝ)) ≤ tail g n-tail g m ∧
    tail g n-tail g m ≤ 1/(m:ℝ)-1/(n:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases hn.eq_or_lt with he|hl
    · rw [← he]
      simp
    have hmn : m ≤ n := by omega
    obtain ⟨a,b⟩ := ih hmn
    have hx : (1:ℝ) ≤ n := by exact_mod_cast hm.trans hmn
    obtain ⟨c,d⟩ := h.log_quad hx (show (n:ℝ) ≤ n+1 by linarith) (by linarith)
    rw [Nat.cast_succ]
    constructor <;> linarith [tail_step g n]

theorem tail_bound (hY : g 250000 ≤ 13) {X : ℝ} (hx : 250000 ≤ X) :
    |tail g X - tail g 250000| ≤ 28/250000 := by
  let n := ⌊X⌋₊
  have hx0 : 0 < X := by linarith
  have hn : 250000 ≤ n := (Nat.le_floor_iff hx0.le).mpr (by norm_num; exact hx)
  have hnx : (n:ℝ) ≤ X := Nat.floor_le hx0.le
  have hs : X - (n:ℝ) ≤ 1 := by unfold n; linarith [Nat.lt_floor_add_one X]
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : 0 < (n:ℝ) := by linarith
  obtain ⟨a,b⟩ := h.tail_nat 250000 n (by decide) hn
  norm_num [density] at a b
  obtain ⟨_,d⟩ := h.log_quad hp hnx hs
  have h₁ : 0 ≤ g n := by linarith [h.mono zero_lt_one hp,h.one]
  have h₂ := h.mono hpos hnx
  have h₃ : primitive g n ≤ primitive g X := by
    unfold primitive
    nlinarith
  have h₄ := mul_le_of_le_one_left (div_nonneg h₁ hpos.le) hs
  have he : tail g X-tail g n = primitive g n-primitive g X := by
    unfold tail primitive rows
    rw [Nat.floor_natCast]
    change (∑ j ∈ Icc 1 n, g j / j) - _ - ((∑ j ∈ Icc 1 n, g j / j)-_) = _
    ring
  unfold density at d
  rw [one_div, one_div] at d
  apply abs_le.mpr
  constructor <;> linarith [inv_pos.mpr hx0,inv_pos.mpr hpos]

end LogLaws

end
end Erdos708.FloorKernels
