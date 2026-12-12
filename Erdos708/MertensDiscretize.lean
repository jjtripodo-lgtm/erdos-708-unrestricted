module
public import Erdos708.MertensRough
public import Erdos708.MertensCycle

@[expose] public section

set_option warningAsError true
namespace Erdos708.Mertens
open Finset FloorKernels
open scoped Classical
noncomputable section

def cutoff (T : ℝ) (k : ℕ) := Real.exp ((k:ℝ)*T)
def D (y T : ℝ) (k : ℕ) := H (primes y) (cutoff T k)
def count (q : ℝ) (k : ℕ) := ∑ j ∈ range k, if q ≤ j then (1:ℝ) else 0

variable {γ y T : ℝ} {m n k : ℕ}

theorem count_bounds {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    0 ≤ max 0 ((k:ℝ)-q) - count q k ∧ max 0 ((k:ℝ)-q) - count q k ≤ 1 := by
  induction k with
  | zero => simp [count,hq]
  | succ k ih =>
    rw [count,sum_range_succ,Nat.cast_succ]
    change 0 ≤ max 0 ((k:ℝ)+1-q) - (count q k + _) ∧ _
    by_cases h : q ≤ k
    · rw [max_eq_right (by linarith : (0:ℝ) ≤ k+1-q),ite_eq_left h]
      rw [max_eq_right (sub_nonneg.mpr h)] at ih
      unfold count at *
      constructor <;> linarith
    have h0 : count q k = 0 := by
      apply sum_eq_zero
      intro i hi
      exact ite_eq_right (not_le.mpr (lt_trans (by exact_mod_cast mem_range.mp hi : (i:ℝ) < k)
        (not_le.mp h)))
    unfold count at h0 ⊢
    rw [ite_eq_right h,h0]
    constructor
    · simp
    · simpa using (max_le (zero_le_one : (0:ℝ) ≤ 1) (show (k:ℝ)+1-q ≤ 1 by linarith))

theorem cutoff_pos (T : ℝ) (k : ℕ) : 0 < cutoff T k := Real.exp_pos _

theorem cutoff_mono (ht : 0 ≤ T) {i j : ℕ} (h : i ≤ j) : cutoff T i ≤ cutoff T j :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ht)

theorem cutoff_iff (ht : 0 < T) (hn : 0 < n) :
    (n:ℝ) ≤ cutoff T k ↔ Real.log n/T ≤ k := by
  rw [div_le_iff₀ ht,Real.log_le_iff_le_exp (by exact_mod_cast hn : (0:ℝ)<n)]
  rfl

theorem initial_D (hy : 250000 ≤ y) (ht : 0 < T) (he : Real.log y = m*T)
    (hk : k ≤ m) : D y T k = 1 := by
  have hx : cutoff T m = y := by
    rw [cutoff,← he,Real.exp_log (by linarith : 0 < y)]
  have hle := (cutoff_mono ht.le hk).trans hx.le
  have hr : 1 ≤ cutoff T k := Real.one_le_exp (by positivity)
  have h1 : 1 ∈ cells (primes y) (cutoff T k) := (mem_cells (cutoff_pos _ _).le).mpr
    ⟨Nat.one_pos, by simpa using hr, free_one (listed y)⟩
  unfold D H
  rw [sum_eq_single_of_mem 1 h1]
  · simp
  intro i hi hi'
  obtain ⟨hp,hc,hf⟩ := (mem_cells (cutoff_pos _ _).le).mp hi
  exact (hi' (free_cut (by linarith : 1 ≤ y) hp (hc.trans hle) hf)).elim

theorem sum_D (y : ℝ) (ht : 0 < T) {l : ℕ} (hl : l ≤ k) :
    (∑ j ∈ range l, D y T j) = ∑ n ∈ cells (primes y) (cutoff T k),
      count (Real.log n/T) l * (n:ℝ)⁻¹ := by
  unfold count
  simp only [sum_mul]
  rw [sum_comm (s:=cells (primes y) (cutoff T k))]
  apply sum_congr rfl
  intro j hj
  let S := cells (primes y) (cutoff T k)
  have hsub : S.filter (fun n : ℕ => Real.log n/T ≤ j) = cells (primes y) (cutoff T j) := by
    ext n
    rw [mem_filter]
    constructor
    · rintro ⟨hs,hq⟩
      obtain ⟨hn,_,hf⟩ := (mem_cells (cutoff_pos _ _).le).mp hs
      exact (mem_cells (cutoff_pos _ _).le).mpr ⟨hn,(cutoff_iff ht hn).mpr hq,hf⟩
    · intro hn
      obtain ⟨hn0,hn1,_⟩ := (mem_cells (cutoff_pos _ _).le).mp hn
      exact ⟨cells_mono (cutoff_pos _ _).le (cutoff_mono ht.le ((mem_range.mp hj).le.trans hl)) hn,
        (cutoff_iff ht hn0).mp hn1⟩
  rw [D,H,← hsub,sum_filter]
  simp only [ite_mul,one_mul,zero_mul]
  rfl

theorem point_error (h : Regular γ) (hy : 250000 ≤ y) (ht : 4 ≤ T)
    (he : Real.log y = m*T) (k : ℕ) {n : ℕ}
    (hn : n ∈ cells (primes y) (cutoff T k)) :
    |(k:ℝ) - count (Real.log n/T) k - Real.log n/T +
      (mass y (cutoff T k / n)/T - count (Real.log n/T) (k-m))| ≤ 3 := by
  have hp : 0 < T := by linarith
  obtain ⟨hn0,hn1,_⟩ := (mem_cells (cutoff_pos _ _).le).mp hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hq : 0 ≤ Real.log n/T :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn0)) hp.le
  have hqk := (cutoff_iff hp hn0).mp hn1
  have h1 := count_bounds hq k
  rw [max_eq_right (sub_nonneg.mpr hqk)] at h1
  have h2 := count_bounds hq (k-m)
  have h3 := h.estimate hy (div_pos (cutoff_pos T k) hn')
  have heq : max 0 (Real.log (cutoff T k / n)-Real.log y) =
      max 0 (((k-m:ℕ):ℝ)-Real.log n/T)*T := by
    rw [Real.log_div (cutoff_pos _ _).ne' hn'.ne',cutoff,Real.log_exp,he]
    by_cases hl : m ≤ k
    · rw [Nat.cast_sub hl, max_mul_of_nonneg _ _ hp.le,zero_mul,sub_mul,div_mul_cancel₀ _ hp.ne']
      congr 1
      ring
    · have hh : (k:ℝ) ≤ m := by exact_mod_cast (not_le.mp hl).le
      have hlog := Real.log_nonneg (by exact_mod_cast hn0 : (1:ℝ) ≤ n)
      rw [Nat.sub_eq_zero_of_le (not_le.mp hl).le,Nat.cast_zero,max_eq_left (by linarith :
          0-Real.log n/T ≤ 0),zero_mul]
      exact max_eq_left (by linarith [mul_le_mul_of_nonneg_right hh hp.le])
  rw [heq,abs_le] at h3
  have hu : mass y (cutoff T k/n)/T ≤ max 0 (((k-m:ℕ):ℝ)-Real.log n/T)+1 :=
    (div_le_iff₀ hp).mpr (by linarith)
  have hl : max 0 (((k-m:ℕ):ℝ)-Real.log n/T)-1 ≤ mass y (cutoff T k/n)/T :=
    (le_div_iff₀ hp).mpr (by linarith)
  rw [abs_le]
  constructor <;> linarith


theorem renewal (h : Regular γ) (hy : 250000 ≤ y) (ht : 4 ≤ T)
    (he : Real.log y = m*T) : Renewal (D y T) m := by
  have hp : 0 < T := by linarith
  refine ⟨fun _ hk => initial_D hy hp he hk,fun k => ?_⟩
  let S := cells (primes y) (cutoff T k)
  let e := fun n : ℕ => (k:ℝ) - count (Real.log n/T) k - Real.log n/T +
      (mass y (cutoff T k/n)/T - count (Real.log n/T) (k-m))
  have heq : (k:ℝ)*D y T k-(∑ j ∈ range k, D y T j)-(∑ j ∈ range (k-m), D y T j) =
      ∑ n ∈ S, e n * (n:ℝ)⁻¹ := by
    rw [sum_D y hp (le_refl k), sum_D y hp (Nat.sub_le k m)]
    have hz : (∑ n ∈ S, mass y (cutoff T k/n)/T * (n:ℝ)⁻¹) =
        ∑ n ∈ S, Real.log n/T * (n:ℝ)⁻¹ := by
      have ho := congrArg (fun a : ℝ => a*T⁻¹) (log_convolution y (cutoff_pos T k).le)
      rw [sum_mul,sum_mul] at ho
      simp only [div_eq_mul_inv,mul_right_comm _ T⁻¹]
      exact ho
    unfold e
    simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
    rw [hz,D,H,mul_sum]
    unfold S
    ring
  rw [heq]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [D,H,mul_sum]
  apply sum_le_sum
  intro n hn
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right (point_error h hy ht he k hn) (by positivity)

end
end Erdos708.Mertens
