module
public import Erdos708.ClockSampling
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 1500000
namespace Erdos708.Slim
open Erdos708.ProductClock
open Finset

private theorem floor_pair (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ) + 1 := by
  refine ⟨round_down a b hb, ?_⟩
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  have h := Nat.mod_add_div a b
  rw [Nat.mul_comm b] at h
  have hm := Nat.mod_lt a hb
  have hlt : a ≤ (a/b+1)*b := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact_mod_cast hlt

private theorem scaled_mul {z t a v c : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (ht : t ≤ 1)
    (ha : 0 ≤ a) (hv : v ≤ S*z ∧ S*z ≤ v + 1)
    (hh : a ≤ S*t ∧ S*t ≤ a + c) :
    a*v/S ≤ S*(t*z) ∧ S*(t*z) ≤ a*v/S + (c+1) := by
  have h₁ := mul_le_mul_of_nonneg_left hv.1 ha
  have h₂ := mul_le_mul_of_nonneg_left hv.2 ha
  have h₃ := mul_le_mul_of_nonneg_right hh.1 hz0
  have h₄ := mul_le_mul_of_nonneg_right hh.2 hz0
  have h₅ : a ≤ (S:ℝ) := hh.1.trans (by simpa using mul_le_mul_of_nonneg_left ht Spos.le)
  have hc : 0 ≤ c := by linarith only [hh.1, hh.2]
  constructor
  · apply (div_le_iff₀ Spos).mpr
    linarith only [h₁,mul_le_mul_of_nonneg_right h₃ Spos.le]
  · apply sub_le_iff_le_add.mp
    apply (le_div_iff₀ Spos).mpr
    linarith only [h₂,h₅,mul_le_mul_of_nonneg_right h₄ Spos.le,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz1 hc) Spos.le]

private theorem term_pair {v : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hv : (v:ℝ) ≤ S*z ∧ S*z ≤ v + 1) (i : ℕ) :
    (logTerm v i:ℝ) ≤ S*z^(2*i+1) ∧
      S*z^(2*i+1) ≤ (logTerm v i:ℝ)+(3*(i:ℝ)+1) := by
  induction i with
  | zero => simpa only [Nat.cast_zero, mul_zero, zero_add, pow_one, logTerm] using hv
  | succ i ih =>
    have h := scaled_mul hz0 hz1 (pow_le_one₀ hz0 hz1) (Nat.cast_nonneg _) hv ih
    have hh := scaled_mul hz0 hz1 ((mul_le_of_le_one_left hz0 (pow_le_one₀ hz0 hz1)).trans hz1)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) Spos.le) hv h
    have he : z^(2*(i+1)+1) = z^(2*i+1)*z*z := by
      rw [show 2*(i+1)+1 = (2*i+1)+1+1 by omega, pow_succ, pow_succ]
    have hp := floor_pair (logTerm v i*v*v) (S*S) (by decide)
    rw [logTerm, he]
    push_cast at hp ⊢
    have ee : (logTerm v i:ℝ)*v/S*v/S = (logTerm v i:ℝ)*v*v/(S*S) := by ring
    rw [ee] at hh
    exact ⟨hp.1.trans hh.1, by linarith only [hh.2,hp.2]⟩

private theorem series_pair {v : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hv : (v:ℝ) ≤ S*z ∧ S*z ≤ v + 1) (n : ℕ) :
    let a := nsum (fun i => 2*logTerm v i/(2*i+1)) n
    let t := ∑ i ∈ range n, z^(2*i+1)/(2*(i:ℝ)+1)
    (a:ℝ) ≤ 2*S*t ∧ 2*S*t ≤ a + 5*(n:ℝ) := by
  dsimp only
  induction n with
  | zero => simp [nsum]
  | succ n ih =>
    have h := term_pair hz0 hz1 hv n
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hn' : 0 < 2*(n:ℝ)+1 := by linarith only [hn]
    have hp := floor_pair (2*logTerm v n) (2*n+1) (by omega)
    push_cast at hp
    have h₁ := (le_div_iff₀ hn').mp hp.1
    have h₂ := (div_le_iff₀ hn').mp hp.2
    have low : (↑(2*logTerm v n/(2*n+1):ℕ):ℝ) ≤ 2*S*(z^(2*n+1)/(2*(n:ℝ)+1)) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hn').mpr
      linarith only [h₁,h.1]
    have high : 2*S*(z^(2*n+1)/(2*(n:ℝ)+1)) ≤ (↑(2*logTerm v n/(2*n+1):ℕ):ℝ)+5 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hn').mpr
      linarith only [h₂,h.2,hn]
    rw [nsum, Nat.cast_add, sum_range_succ, Nat.cast_succ]
    constructor
    · linarith only [ih.1,low]
    · linarith only [ih.2,high]


/-- Abstract only the log laws and the two inequalities in
Mathlib.Analysis.SpecialFunctions.Log.Deriv at order twenty. -/
structure LogSeries (L : ℝ → ℝ) : Prop where
  div : ∀ {x y : ℝ}, 0 < x → 0 < y → L (x/y) = L x - L y
  pow : ∀ n : ℕ, L (2^n) = (n:ℝ)*L 2
  lower : ∀ {z : ℝ}, 0 ≤ z → z < 1 →
    ∑ i ∈ range 20, z^(2*i+1)/(2*(i:ℝ)+1) ≤ 1/2*L ((1+z)/(1-z))
  upper : ∀ {z : ℝ}, 0 ≤ z → z < 1 →
    1/2*L ((1+z)/(1-z)) ≤ (∑ i ∈ range 20, z^(2*i+1)/(2*(i:ℝ)+1)) +
      z^(2*20+1)/(1-z^2)

private theorem log_tail {z : ℝ} (h : 0 ≤ z) (hz : z ≤ 1/3) :
    2*S*(z^41/(1-z^2)) ≤ 1 := by
  have h₂ := pow_le_pow_left₀ h hz 2
  have h₄ := pow_le_pow_left₀ h hz 41
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by linarith only [h₂] : (0:ℝ) < 1-z^2)).mpr
  norm_num [S] at h₂ h₄ ⊢
  linarith only [h₂,h₄]

theorem lowLog_bounds {L : ℝ → ℝ} (H : LogSeries L)
    {x y : ℕ} (hy : 0 < y) (h : y ≤ x) (h' : x ≤ 2*y) :
    (lowLog x y:ℝ) ≤ S*(L x-L y) ∧ S*(L x-L y) ≤ (lowLog x y:ℝ)+10000 := by
  let z := ((x:ℝ)-y)/(x+y)
  have h₀ : (0:ℝ) < y := by exact_mod_cast hy
  have h₁ : (y:ℝ) ≤ x := by exact_mod_cast h
  have h₂ : (x:ℝ) ≤ 2*y := by exact_mod_cast h'
  have h₃ : (0:ℝ) < x+y := by linarith only [h₀,h₁]
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr h₁) h₃.le
  have hu : z ≤ 1/3 := (div_le_iff₀ h₃).mpr (by linarith only [h₂])
  have ht : z < 1 := by linarith only [hu]
  have eq : (1+z)/(1-z) = (x:ℝ)/y := by
    apply (div_eq_iff (by linarith only [ht] : 1-z ≠ 0)).mpr
    dsimp only [z]
    field_simp
    ring
  have hf := floor_pair ((x-y)*S) (x+y) (by omega)
  rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add,
    show ((x:ℝ)-y)*S/(x+y) = S*z by unfold z; ring] at hf
  have hs := series_pair hz ht.le hf 20
  have hl := H.lower hz ht
  have hh := H.upper hz ht
  rw [eq, H.div (lt_of_lt_of_le h₀ h₁) h₀] at hl hh
  dsimp only at hs
  rw [show 2*20+1 = (41:ℕ) by decide] at hh
  unfold lowLog
  constructor
  · linarith only [hs.1,mul_le_mul_of_nonneg_left hl Spos.le]
  · linarith only [hs.2,mul_le_mul_of_nonneg_left hh Spos.le,log_tail hz hu]

theorem log_bounds {L : ℝ → ℝ} (H : LogSeries L)
    {x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 1000) :
    (loLog x:ℝ)/S ≤ L x ∧ L x ≤ (hiLog x:ℝ)/S := by
  have cert : span 1 1001 (fun n => decide (2^(lg n) ≤ n ∧ n ≤ 2*2^(lg n))) = true :=
    by decide +kernel
  obtain ⟨h,h'⟩ := of_decide_eq_true (span_elim cert hx (by omega))
  have hm := lowLog_bounds H (Nat.pow_pos (by decide : 0 < 2)) h h'
  have hd := lowLog_bounds H (show 0 < 1 from by decide)
    (show 1 ≤ 2 from by decide) (by decide)
  have h1 := H.pow 0
  norm_num at h1
  rw [Nat.cast_pow,Nat.cast_ofNat,H.pow] at hm
  rw [Nat.cast_ofNat,Nat.cast_one,h1,sub_zero] at hd
  have hn : 0 ≤ (lg x:ℝ) := Nat.cast_nonneg _
  constructor
  · apply (div_le_iff₀ Spos).mpr
    unfold loLog
    push_cast
    linarith only [hm.1,mul_le_mul_of_nonneg_left hd.1 hn]
  · apply (le_div_iff₀ Spos).mpr
    unfold hiLog loLog
    push_cast
    linarith only [hm.2,mul_le_mul_of_nonneg_left hd.2 hn]

end Erdos708.Slim
