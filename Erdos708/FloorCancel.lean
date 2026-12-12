module
public import Erdos708.FloorReal

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

namespace Cancel
open Real

theorem no_up {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hc : 0 ≤ C)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y - f x ≤ C*(y-x)^2) : f b ≤ f a := by
  have hh (n : ℕ) : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      (n+1:ℝ)*(f y - f x) ≤ C*(y-x)^2 := by
    induction n with
    | zero =>
      intro x y hx hxy hy
      simpa using h x y hx hxy hy
    | succ n ih =>
      intro x y hx hxy hy
      rw [Nat.cast_succ]
      rcases le_total (f y) (f x) with hle|hle
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)).trans
          (mul_nonneg hc (sq_nonneg _))
      have ha := ih x ((x+y)/2) hx (by linarith) (by linarith)
      have hb := ih ((x+y)/2) y (by linarith) (by linarith) hy
      linarith only [ha,hb,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr hle)]
  by_contra! hn
  obtain ⟨n,hg⟩ := exists_nat_gt (C*(b-a)^2/(f b-f a))
  have he := (div_lt_iff₀ (sub_pos.mpr hn)).mp hg
  linarith only [he,hh n a b le_rfl hab le_rfl, hn]

def curve (s d y : ℝ) := Real.log y-2*s*y+d*y^2

theorem sec_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s d : ℝ) :
    (b-a)*(1/b-2*s+2*d*b) - d*(b-a)^2 ≤ curve s d b-curve s d a ∧
    curve s d b-curve s d a ≤ (b-a)*(1/a-2*s+2*d*a) + d*(b-a)^2 := by
  have hb := ha.trans_le hab
  have ht := real_log_laws.tangent ha hb
  have ht' := real_log_laws.tangent hb ha
  have hl : (b-a)*(1/b) ≤ Real.log b-Real.log a := by
    rw [mul_one_div]
    apply (div_le_iff₀ hb).mpr
    linarith
  have hu : Real.log b-Real.log a ≤ (b-a)*(1/a) := by
    rw [mul_one_div]
    apply (le_div_iff₀ ha).mpr
    linarith
  unfold curve
  constructor <;> linarith only [hl,hu]

theorem curve_compare {a b s d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ y, a ≤ y → y ≤ b → 1/y-2*s+2*d*y ≤ 0) :
    curve s d b ≤ curve s d a := by
  apply no_up hab (abs_nonneg d)
  intro x y hx hxy hy
  apply (sec_bounds (ha.trans_le hx) hxy s d).2.trans
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (h x hx (hxy.trans hy)),
    mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg (y-x))]

theorem curve_reverse {a b s d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ y, a ≤ y → y ≤ b → 0 ≤ 1/y-2*s+2*d*y) :
    curve s d a ≤ curve s d b := by
  apply neg_le_neg_iff.mp
  apply no_up (f := fun y => -curve s d y) hab (abs_nonneg d)
  intro x y hx hxy hy
  linarith only [(sec_bounds (ha.trans_le hx) hxy s d).1,
    mul_nonneg (sub_nonneg.mpr hxy) (h y (hx.trans hxy) hy),
    mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg (y-x))]

def S (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) := (∑ k ∈ Icc 1 n, a k/k)+γ
def W (a : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Icc 1 n, a k/k*Real.log k
def A (a : ℕ → ℝ) (n : ℕ) := ∑ k ∈ Icc 1 n, a k/((k:ℝ)*Real.log k)
def G (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :=
  A a n-Real.log (Real.log n)-E a n (Real.log n) γ/Real.log n
def H (a : ℕ → ℝ) (γ c : ℝ) (n : ℕ) (x : ℝ) :=
  A a n + curve (S a γ n) (W a n+c) (1/x) + 3/2

theorem F_eq (a : ℕ → ℝ) (γ : ℝ) (X : ℝ) :
    F a (fun n => Real.log n) X (Real.log X) γ =
      Real.log X*S a γ ⌊X⌋₊ - W a ⌊X⌋₊ - (Real.log X)^2/2 := by
  unfold F S W rows
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

theorem H_eq (a : ℕ → ℝ) (γ c : ℝ) (n : ℕ) (h : Real.log n ≠ 0) :
    H a γ c n (Real.log n) = G a γ n -
      (F a (fun j => Real.log j) n (Real.log n) γ-c)/(Real.log n)^2 := by
  rw [F_eq]
  unfold H G E rows curve
  rw [Nat.floor_natCast,one_div,Real.log_inv]
  unfold S
  field_simp
  ring

theorem step_eq (a : ℕ → ℝ) (γ c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    H a γ c n (Real.log (n+1)) = H a γ c (n+1) (Real.log (n+1)) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos (show (1:ℝ)<n+1 by linarith)
  unfold H A curve S W
  simp only [he, sum_insert (show n+1 ∉ Icc 1 n by simp), Nat.cast_succ]
  field_simp
  ring

theorem slope_eq (a : ℕ → ℝ) (γ c : ℝ) {y : ℝ} (hy : 0 < y)
    {n : ℕ} (hfloor : ⌊Real.exp (1/y)⌋₊ = n) :
    1/y-2*S a γ n + 2*(W a n+c)*y =
      -2*y*(F a (fun j => Real.log j) (Real.exp (1/y)) (Real.log (Real.exp (1/y))) γ-c) := by
  rw [F_eq, hfloor, Real.log_exp]
  field_simp
  ring

theorem slope_slab (a : ℕ → ℝ) (γ c : ℝ) {n : ℕ} (hn : 1 < n)
    {y : ℝ} (h₁ : 1/Real.log (n+1) ≤ y) (h₂ : y ≤ 1/Real.log n) :
    (n:ℝ) ≤ Real.exp (1/y) ∧
    1/y-2*S a γ n + 2*(W a n+c)*y =
      -2*y*(F a (fun j => Real.log j) (Real.exp (1/y)) (Real.log (Real.exp (1/y))) γ-c) := by
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have h0 : (0:ℝ)<n := by linarith
  have hp : 0 < (1:ℝ)/Real.log (n+1) := one_div_pos.mpr (Real.log_pos (by linarith))
  have hy := hp.trans_le h₁
  have hl : Real.log n ≤ 1/y := by
    simpa using one_div_le_one_div_of_le hy h₂
  have hu : 1/y ≤ Real.log (n+1) := by
    simpa using one_div_le_one_div_of_le hp h₁
  have hl' : (n:ℝ) ≤ Real.exp (1/y) := (Real.log_le_iff_le_exp h0).mp hl
  refine ⟨hl',?_⟩
  rcases hu.eq_or_lt with he|he
  · rw [he,Real.exp_log (by linarith : (0:ℝ)<n+1),F_eq,← Nat.cast_succ,Nat.floor_natCast]
    have hd : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    unfold S W
    simp only [hd,sum_insert (show n+1 ∉ Icc 1 n by simp),Nat.cast_succ]
    rw [← he]
    field_simp
    ring
  have hu' : Real.exp (1/y) < n+1 := (Real.lt_log_iff_exp_lt (by linarith : (0:ℝ)<n+1)).mp he
  exact slope_eq a γ c hy ((Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨hl',hu'⟩)

def Within (a : ℕ → ℝ) (γ L R : ℝ) : Prop :=
  ∀ X : ℝ, 250000 ≤ X →
    L ≤ F a (fun j => Real.log j) X (Real.log X) γ ∧
    F a (fun j => Real.log j) X (Real.log X) γ ≤ R

theorem step {a : ℕ → ℝ} {γ L R : ℝ} (hw : Within a γ L R)
    {n : ℕ} (hn : 250000 ≤ n) :
    H a γ L n (Real.log n) ≤ H a γ L (n+1) (Real.log (n+1)) ∧
    H a γ R (n+1) (Real.log (n+1)) ≤ H a γ R n (Real.log n) := by
  have hn' : (250000:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 < n := by omega
  have h2 : (1:ℝ)<n := by linarith
  have hp : 0 < (1:ℝ)/Real.log (n+1) := one_div_pos.mpr (Real.log_pos (by linarith))
  have hle : 1/Real.log (n+1) ≤ 1/Real.log n :=
    one_div_le_one_div_of_le (Real.log_pos h2) (Real.log_le_log (by linarith) (by linarith))
  rw [← step_eq a γ L (by omega : 1 ≤ n),← step_eq a γ R (by omega : 1 ≤ n)]
  unfold H
  constructor
  · refine add_le_add (add_le_add le_rfl ?_) le_rfl
    apply curve_compare hp hle
    intro y hy hz
    obtain ⟨hl,hc⟩ := slope_slab a γ L h1 hy hz
    rw [hc]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (hw _ (hn'.trans hl)).1)
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  apply curve_reverse hp hle
  intro y hy hz
  obtain ⟨hl,hc⟩ := slope_slab a γ R h1 hy hz
  rw [hc]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (hw _ (hn'.trans hl)).2)

theorem propagate {a : ℕ → ℝ} {γ L R : ℝ} (hw : Within a γ L R)
    {n m : ℕ} (hn : 250000 ≤ n) (hm : n ≤ m) :
    H a γ L n (Real.log n) ≤ H a γ L m (Real.log m) ∧
    H a γ R m (Real.log m) ≤ H a γ R n (Real.log n) := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ m hm ih =>
    obtain ⟨h₁,h₂⟩ := step hw (hn.trans hm)
    rw [Nat.cast_succ]
    exact ⟨ih.1.trans h₁,h₂.trans ih.2⟩

def Identified (a : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |A a n-Real.log (Real.log n)-γ| ≤ ε

theorem log_large (d : ℝ) (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ d ≤ Real.log m := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp d)
  refine ⟨max M m, le_max_left _ _,?_⟩
  have h : Real.exp d ≤ ↑(max M m) := hm.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  exact (Real.le_log_iff_exp_le ((Real.exp_pos d).trans_le h)).mpr h

theorem near {a : ℕ → ℝ} {γ ε : ℝ} (h : Identified a γ)
    (he : ∀ m : ℕ, 250000 ≤ m → |E a m (Real.log m) γ| ≤ 0.11)
    (hε : 0 < ε) {n : ℕ} (hn : 250000 ≤ n) :
    ∃ m : ℕ, n ≤ m ∧ |G a γ m-γ| ≤ ε := by
  obtain ⟨N,hN⟩ := h (ε/2) (by linarith)
  obtain ⟨m,hm,hlog⟩ := log_large (1/ε) (max N n)
  have hmn := (le_max_right N n).trans hm
  have hpos := (one_div_pos.mpr hε).trans_le hlog
  have hl : 1 ≤ ε*Real.log m := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hlog
  have hh : |E a m (Real.log m) γ / Real.log m| ≤ ε/2 := by
    rw [abs_div, abs_of_pos hpos]
    apply (div_le_iff₀ hpos).mpr
    exact (he m (hn.trans hmn)).trans (by linarith)
  obtain ⟨hp,hq⟩ := abs_le.mp hh
  obtain ⟨ha,hb⟩ := abs_le.mp (hN m ((le_max_left N n).trans hm))
  refine ⟨m,hmn,abs_le.mpr ?_⟩
  unfold G
  constructor <;> linarith

theorem endpoints {a : ℕ → ℝ} {γ L R : ℝ} (hw : Within a γ L R)
    (h : Identified a γ) (he : ∀ m : ℕ, 250000 ≤ m → |E a m (Real.log m) γ| ≤ 0.11)
    {n : ℕ} (hn : 250000 ≤ n) :
    H a γ L n (Real.log n) ≤ γ ∧ γ ≤ H a γ R n (Real.log n) := by
  have hs (ε : ℝ) (hε : 0 < ε) :
      H a γ L n (Real.log n) ≤ γ+ε ∧ γ-ε ≤ H a γ R n (Real.log n) := by
    obtain ⟨m,hm,hh⟩ := near h he hε hn
    have hm' : (250000:ℝ) ≤ m := by exact_mod_cast hn.trans hm
    have hlog := Real.log_pos (show (1:ℝ)<m by linarith)
    obtain ⟨h₁,h₂⟩ := propagate hw hn hm
    obtain ⟨h₃,h₄⟩ := hw m hm'
    obtain ⟨h₅,h₆⟩ := abs_le.mp hh
    rw [H_eq _ _ _ _ hlog.ne'] at h₁ h₂
    have ht := div_nonneg (sub_nonneg.mpr h₃) (sq_nonneg (Real.log m))
    have ht' := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₄) (sq_nonneg (Real.log m))
    constructor <;> linarith
  constructor
  · by_contra! hu
    linarith [(hs ((H a γ L n (Real.log n)-γ)/2) (by linarith)).1]
  by_contra! hu
  linarith [(hs ((γ-H a γ R n (Real.log n))/2) (by linarith)).2]

theorem cancellation {a : ℕ → ℝ} {γ L R : ℝ} (hw : Within a γ L R)
    (h : Identified a γ) (he : ∀ m : ℕ, 250000 ≤ m → |E a m (Real.log m) γ| ≤ 0.11)
    {n : ℕ} (hn : 250000 ≤ n) :
    |Real.log n * (A a n - Real.log (Real.log n)-γ) - E a n (Real.log n) γ| ≤
      (R-L)/Real.log n := by
  obtain ⟨h₁,h₂⟩ := endpoints hw h he hn
  have hn' : (250000:ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.log_pos (show (1:ℝ)<n by linarith)
  rw [H_eq _ _ _ _ hp.ne'] at h₁ h₂
  obtain ⟨hl,hu⟩ := hw n hn'
  unfold G at h₁ h₂
  field_simp at h₁ h₂
  apply abs_le.mpr
  constructor
  · rw [← neg_div]
    apply (div_le_iff₀ hp).mpr
    linarith only [h₂,hl]
  apply (le_div_iff₀ hp).mpr
  linarith only [h₁,hu]

end Cancel
end
end Erdos708.FloorKernels
