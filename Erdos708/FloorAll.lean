module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

def rows (X : ℝ) := Finset.Icc 1 ⌊X⌋₊

theorem row_mem {n : ℕ} {X : ℝ} (hx : 0 ≤ X) :
    n ∈ rows X ↔ 0 < n ∧ (n:ℝ) ≤ X := by
  simp only [rows, mem_Icc, Nat.le_floor_iff hx]
  rfl

theorem row_prod {n m : ℕ} {X : ℝ} (hx : 0 ≤ X) :
    n ∈ rows X ∧ m ∈ rows (X/n) ↔ n*m ∈ rows X := by
  rw [row_mem hx, row_mem (div_nonneg hx (Nat.cast_nonneg _)), row_mem hx]
  constructor
  · rintro ⟨⟨hn,_⟩,hm,h⟩
    refine ⟨Nat.mul_pos hn hm, ?_⟩
    rw [Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp h
  rintro ⟨hnm,hx'⟩
  have hn : 0<n := Nat.pos_of_mul_pos_right hnm
  have hm : 0<m := Nat.pos_of_mul_pos_left hnm
  have hle : n ≤ n*m := Nat.le_mul_of_pos_right _ hm
  refine ⟨⟨hn,(show (n:ℝ) ≤ ↑(n*m) by exact_mod_cast hle).trans hx'⟩,hm,?_⟩
  apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
  rwa [mul_comm, ← Nat.cast_mul]

/-- Divisor-sum identity, with arbitrary real weights on the products. -/
theorem convolution {a l : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n)
    (f : ℕ → ℝ) {X : ℝ} (hx : 0 ≤ X) :
    (∑ n ∈ rows X, a n * ∑ m ∈ rows (X/n), f (n*m)) =
      ∑ n ∈ rows X, l n * f n := by
  calc
    _ = ∑ p ∈ (rows X).sigma (fun n => rows (X/n)), a p.1 * f (p.1*p.2) := by
      rw [sum_sigma]
      simp only [Finset.mul_sum]
    _ = ∑ p ∈ (rows X).sigma Nat.divisors, a p.2 * f p.1 := by
      apply sum_bij (fun p _ => ⟨p.1*p.2,p.1⟩)
      · rintro ⟨n,m⟩ hnm
        have hrow : n*m ∈ rows X := (row_prod hx).mp (mem_sigma.mp hnm)
        exact mem_sigma.mpr ⟨hrow,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,((row_mem hx).mp hrow).1.ne'⟩⟩
      · rintro ⟨n,m⟩ hn ⟨o,r⟩ _ he
        have h₁ : n*m = o*r := congrArg Sigma.fst he
        have h₂ : n = o := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
        subst o
        have h₃ : 0<n := ((row_mem hx).mp (mem_sigma.mp hn).1).1
        rw [Nat.mul_left_cancel h₃ h₁]
      · rintro ⟨n,m⟩ hp
        obtain ⟨hn,hd⟩ := mem_sigma.mp hp
        have hd' : m ∣ n := (Nat.mem_divisors.mp hd).1
        refine ⟨⟨m,n/m⟩, mem_sigma.mpr ((row_prod hx).mpr ?_), ?_⟩
        · simpa only [Nat.mul_div_cancel' hd'] using hn
        simp only [Nat.mul_div_cancel' hd']
      · intro p _
        rfl
    _ = _ := by
      rw [sum_sigma]
      apply sum_congr rfl
      intro n hn
      change (∑ d ∈ n.divisors, a d * f n) = l n * f n
      rw [← sum_mul, h n ((row_mem hx).mp hn).1]

end
end Erdos708.FloorKernels
set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

def T (a : ℕ → ℝ) (X : ℝ) (f : ℝ → ℝ) := ∑ n ∈ rows X, a n * f (X/n) / X
def harmonic (x : ℝ) := ∑ n ∈ rows x, (1:ℝ)/n

def E (a : ℕ → ℝ) (X x γ : ℝ) := (∑ n ∈ rows X, a n/n) - x + γ
def F (a l : ℕ → ℝ) (X x γ : ℝ) :=
  (∑ n ∈ rows X, a n/n*(x-l n)) - x^2/2 + γ*x

def second (log : ℝ → ℝ) (t : ℝ) := t*(harmonic t - log t)

theorem T_first (a : ℕ → ℝ) {X : ℝ} (hx : 0 < X) (x γ : ℝ) :
    T a X id = x - γ + E a X x γ := by
  unfold E
  rw [show x - γ + ((∑ n ∈ rows X, a n/n) - x + γ) = ∑ n ∈ rows X, a n/n by ring]
  apply sum_congr rfl
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast ((row_mem hx.le).mp hn).1
  simp only [id]
  field_simp

theorem T_second {a l : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n)
    (log : ℝ → ℝ) {X : ℝ} (hx : 0 < X) (x γ : ℝ)
    (hl : ∀ n ∈ rows X, log (X/n) = x-l n) :
    T a X (second log) =
      γ*x + ((∑ n ∈ rows X, l n/n) - x^2/2) - F a l X x γ := by
  have hc := convolution h (fun n => (1:ℝ)/n) hx.le
  simp only [Nat.cast_mul, one_div, mul_inv_rev, ← Finset.sum_mul] at hc
  calc
    _ = ∑ n ∈ rows X, (a n * ((∑ m ∈ rows (X/n), (m:ℝ)⁻¹) * (n:ℝ)⁻¹) - a n/n*(x-l n)) := by
      apply sum_congr rfl
      intro n hn
      have hn' : (0:ℝ)<n := by exact_mod_cast ((row_mem hx.le).mp hn).1
      simp only [second, harmonic, hl n hn, one_div]
      field_simp
    _ = _ := by
      rw [sum_sub_distrib, hc]
      simp only [F, div_eq_mul_inv]
      ring

end
end Erdos708.FloorKernels
set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

def floorK (k t : ℝ) := (⌊t/k⌋₊ : ℝ)
def triK (k t : ℝ) := floorK k t - floorK k t * (floorK k t+1)/(2*(t/k))
def L (l : ℕ → ℝ) (X : ℝ) := ∑ n ∈ rows X, l n
def J (l : ℕ → ℝ) (X : ℝ) := ∑ n ∈ rows X, l n * (1-n/X)

theorem sum_to (m : ℕ) : (∑ j ∈ Icc 1 m, (j:ℝ)) = (m:ℝ)*(m+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp), ih, Nat.cast_succ]
    ring

theorem sum_tri {v : ℝ} :
    (∑ j ∈ rows v, (1 - (j:ℝ)/v)) =
      (⌊v⌋₊ : ℝ) - (⌊v⌋₊ : ℝ) * ((⌊v⌋₊ : ℝ)+1)/(2*v) := by
  simp only [rows, sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, sum_to, sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [mul_inv_rev]
  ring

theorem rows_sub {k X : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ X) : rows (X/k) ⊆ rows X := by
  intro n hn
  obtain ⟨hn,hm⟩ := (row_mem (div_nonneg hx (by linarith : 0 ≤ k))).mp hn
  exact (row_mem hx).mpr ⟨hn,hm.trans (div_le_self hx hk)⟩

theorem weighted {a l : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n)
    (f : ℕ → ℝ) {k X : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ X) :
    (∑ n ∈ rows X, a n * ∑ m ∈ rows (X/k/n), f (n*m)) =
      ∑ n ∈ rows (X/k), l n * f n := by
  rw [← convolution h f (div_nonneg hx (by linarith : 0 ≤ k))]
  symm
  apply sum_subset (rows_sub hk hx)
  intro n hn hnot
  have hn' := ((row_mem hx).mp hn).1
  have hn'' : (0:ℝ)<n := by exact_mod_cast hn'
  have hu : X/k < n := lt_of_not_ge fun hle =>
    hnot ((row_mem (div_nonneg hx (by linarith : 0 ≤ k))).mpr ⟨hn',hle⟩)
  have hem : rows (X/k/n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hj,h⟩ := (row_mem (div_nonneg (div_nonneg hx (by linarith : 0 ≤ k)) hn''.le)).mp hj
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    exact (div_lt_one hn'').mpr hu |>.not_ge (h1.trans h)
  simp [hem]

theorem T_floor {a l : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n)
    {k X : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ X) :
    T a X (floorK k) = L l (X/k)/X := by
  have hh := weighted h (fun _ => 1) hk hx
  simp only [sum_const, rows, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hh
  unfold T floorK L
  simp_rw [div_right_comm X _ k]
  simp only [div_eq_mul_inv, ← sum_mul]
  simp only [rows, div_eq_mul_inv] at hh ⊢
  rw [hh]

theorem T_triangle {a l : ℕ → ℝ} (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n)
    {k X : ℝ} (hk : 1 ≤ k) (hx : 0 < X) :
    T a X (triK k) = J l (X/k)/X := by
  unfold T J
  rw [← weighted h (fun m => 1-(m:ℝ)/(X/k)) hk hx.le]
  simp only [div_eq_mul_inv, ← sum_mul]
  apply congrArg (· * X⁻¹)
  apply sum_congr rfl
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast ((row_mem hx.le).mp hn).1
  have hk' : 0 < k := by linarith
  have hi (m : ℕ) : (↑(n*m):ℝ) * (X*k⁻¹)⁻¹ = (m:ℝ)/(X/k/n) := by
    rw [Nat.cast_mul]
    field_simp
  simp_rw [hi]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv X k, sum_tri]
  unfold triK floorK
  rw [div_right_comm X n k]

end
end Erdos708.FloorKernels
set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


def MassBound (a : ℕ → ℝ) (B : ℝ) :=
  ∀ X : ℝ, 0 < X → (∑ n ∈ rows X, a n) ≤ B*X

def LocalBound (m e d : ℝ) (f : ℝ → ℝ) :=
  (∀ t : ℝ, 1 ≤ t → t ≤ m → f t ≤ e) ∧ (∀ t : ℝ, m < t → f t ≤ d)

/-- Splitting by the inverse variable turns an exterior error d into d/m. -/
theorem two_cells {a : ℕ → ℝ} {B m e d X : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hmass : MassBound a B)
    (hm : 1 ≤ m) (he : 0 ≤ e) (hd : 0 ≤ d) (hx : 0 < X)
    {f : ℝ → ℝ} (h : LocalBound m e d f) :
    T a X f ≤ B*(e+d/m) := by
  have hm' : 0 < m := by linarith
  have hsub := rows_sub hm hx.le
  have heq : (∑ n ∈ rows X, if n ∈ rows (X/m) then a n * d else 0) =
      ∑ n ∈ rows (X/m), a n * d := by
    rw [← sum_filter]
    congr 1
    ext n
    simp only [mem_filter]
    exact and_iff_right_of_imp (fun h => hsub h)
  have hsum : (∑ n ∈ rows X, a n * f (X/n)) ≤
      ∑ n ∈ rows X, (a n * e + if n ∈ rows (X/m) then a n * d else 0) := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hn₁,hn₂⟩ := (row_mem hx.le).mp hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn₁
    by_cases hv : X/n ≤ m
    · have hle := h.1 _ ((one_le_div hn').mpr hn₂) hv
      apply (mul_le_mul_of_nonneg_left hle (ha n)).trans
      apply le_add_of_nonneg_right
      split
      · exact mul_nonneg (ha n) hd
      exact le_rfl
    have hh := lt_of_not_ge hv
    have hn'': n ∈ rows (X/m) := by
      apply (row_mem (div_nonneg hx.le hm'.le)).mpr
      refine ⟨hn₁,(le_div_iff₀ hm').mpr ?_⟩
      rw [mul_comm]
      exact ((lt_div_iff₀ hn').mp hh).le
    rw [ite_eq_left hn'']
    exact (mul_le_mul_of_nonneg_left (h.2 _ hh) (ha n)).trans
      (le_add_of_nonneg_left (mul_nonneg (ha n) he))
  rw [sum_add_distrib, heq, ← sum_mul, ← sum_mul] at hsum
  have hfin := hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_right (hmass X hx) he)
    (mul_le_mul_of_nonneg_right (hmass _ (div_pos hx hm')) hd))
  unfold T
  simp only [div_eq_mul_inv, ← sum_mul]
  apply (mul_le_mul_of_nonneg_right hfin (inv_nonneg.mpr hx.le)).trans
  field_simp
  linarith

end
end Erdos708.FloorKernels
