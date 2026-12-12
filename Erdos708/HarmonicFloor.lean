module
public import Erdos708.SlimCorrection
public import Erdos708.FloorReal
public import Mathlib.NumberTheory.Harmonic.Defs

@[expose] public section


set_option warningAsError true
set_option maxHeartbeats 1400000
namespace Erdos708.Slim

private theorem squeeze (k : ℕ) (hk : 1 ≤ k) (a b : ℝ) (h : ∀ n : ℕ, k ≤ n → a ≤ b + 1/(n:ℝ)) :
    a ≤ b := by
  by_contra! hlt
  have hd : 0 < a-b := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(a-b))
  let n := max k m
  have hn : k ≤ n := le_max_left _ _
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast (le_max_right k m)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc := (div_lt_iff₀ hd).mp (hm.trans_le hm')
  rw [mul_comm] at hc
  have hi := (div_lt_iff₀ hn').mpr hc
  linarith only [hi,h n hn]

theorem bracket_all (k : ℕ) (hk : 1 ≤ k) {L : ℝ → ℝ} {H : ℕ → ℝ} {γ : ℝ}
    (hs : ∀ n : ℕ, H (n+1) = H n + 1/(n+1:ℝ))
    (hc : ∀ n : ℕ, k ≤ n → γ ≤ H n - L n ∧ H n - L n ≤ γ+1/(n:ℝ))
    (hlog : ∀ x : ℝ, 1 ≤ x →
      let z := 1/(2*x+1)
      2*z ≤ L (x+1)-L x ∧ L (x+1)-L x ≤ 2*z+2*z^3/3+2*z^5/(1-z^2)) :
    H k - L k - 1/(2*k:ℝ) + 1/(16*(k:ℝ)^2) ≤ γ ∧
      γ ≤ H k - L k - 1/(2*k:ℝ) + 1/(8*(k:ℝ)^2) := by
  let q (c : ℝ) (n : ℕ) := H n - L n - 1/(2*(n:ℝ)) + 1/(c*(n:ℝ)^2)
  have hm : ∀ n : ℕ, k ≤ n →
      q 16 k ≤ q 16 n ∧ q 8 n ≤ q 8 k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ n hn ih =>
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have he := correction_step hn' (hlog _ hn').1 (hlog _ hn').2
      refine ⟨ih.1.trans ?_, le_trans ?_ ih.2⟩
      · unfold q
        rw [hs, Nat.cast_succ]
        linarith only [he.1]
      · unfold q
        rw [hs, Nat.cast_succ]
        linarith only [he.2]
  suffices hq : q 16 k ≤ γ ∧ γ ≤ q 8 k by
    unfold q at hq
    exact hq
  constructor
  · apply squeeze k hk
    intro n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hh : 1/(16*(n:ℝ)^2) ≤ 1/(2*(n:ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [hn']
    apply (hm n hn).1.trans
    unfold q
    linarith only [(hc n hn).2,hh]
  · apply squeeze k hk
    intro n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hh : 1/(2*(n:ℝ)) ≤ 1/(n:ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [hn']
    have hp : 0 ≤ 1/(8*(n:ℝ)^2) := by positivity
    apply le_trans _ (add_le_add_left (hm n hn).2 (1/(n:ℝ)))
    unfold q
    linarith only [(hc n hn).1,hh,hp]

end Erdos708.Slim

namespace Erdos708.FloorKernels
open Finset

theorem harmonic_cast (x : ℝ) :
    harmonic x = (_root_.harmonic ⌊x⌋₊ : ℝ) := by
  unfold harmonic rows
  generalize ⌊x⌋₊ = n
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, sum_insert (by simp), ih, harmonic_succ]
    push_cast
    ring

theorem floor_transfer {x γ H : ℝ} (hx : 300 < x)
    (h : H - Real.log ⌊x⌋₊ - 1/(2*(⌊x⌋₊:ℝ)) + 1/(16*(⌊x⌋₊:ℝ)^2) ≤ γ ∧
      γ ≤ H - Real.log ⌊x⌋₊ - 1/(2*(⌊x⌋₊:ℝ)) + 1/(8*(⌊x⌋₊:ℝ)^2)) :
    |x*(H-Real.log x-γ)| ≤ 58/100 := by
  have hx' : 0 < x := by linarith
  set n := (⌊x⌋₊ : ℝ)
  have hn : n ≤ x := Nat.floor_le hx'.le
  have hu : x < n+1 := Nat.lt_floor_add_one _
  have hp : 299 < n := by linarith
  have hn' : 0 < n := by linarith
  have hl := Real.log_le_log hn' hn
  have hd := Real.log_le_sub_one_of_pos (div_pos hx' hn')
  rw [Real.log_div hx'.ne' hn'.ne'] at hd
  have hu' : x/n - 1 ≤ 1/n := by field_simp; linarith
  have h1 : 1/(2*n) + 1/(8*n^2) ≤ 51/(100*n) := by field_simp; linarith
  have h2 : 0 ≤ 1/(16*n^2) := by positivity
  have h3 : 1/(2*n) + 1/(2*n) = 1/n := by ring
  have h4 : 0 ≤ 1/(8*n^2) := by positivity
  have hw : |H-Real.log x-γ| ≤ 51/(100*n) :=
    abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  rw [abs_mul,abs_of_pos hx']
  apply (mul_le_mul_of_nonneg_left hw hx'.le).trans
  field_simp
  linarith

end Erdos708.FloorKernels

