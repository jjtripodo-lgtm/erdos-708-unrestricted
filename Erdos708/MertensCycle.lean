module
public import Erdos708.BuchstabVariation

@[expose] public section


/-! Stable discrete comparison of an approximate renewal law with the
coefficient sequence for permutations without small cycles. -/
set_option warningAsError true
namespace Erdos708.Mertens
open Finset Buchstab
noncomputable section

def cumulative (m n : ℕ) : ℝ := ∑ j ∈ range (n+1), family m j

def Renewal (D : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ k : ℕ, k ≤ m → D k = 1) ∧
  ∀ k : ℕ, |(k:ℝ)*D k - (∑ j ∈ range k, D j) - ∑ j ∈ range (k-m), D j| ≤ 3*D k

theorem cumulative_shift (m k : ℕ) :
    cumulative m k = ((m+k+1:ℕ):ℝ)*family m (m+k+1) := by
  rw [(family_law m).2, show m+k+1-m=k+1 by omega]
  rfl

theorem cumulative_first (m k : ℕ) (hk : k ≤ m) : cumulative m k = 1 := by
  unfold cumulative
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos k)) _,
    (family_law m).1]
  intro i hi hi0
  have h := (family_law m).2 i
  have hm : i ≤ m := le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hk
  rw [Nat.sub_eq_zero_of_le hm, sum_range_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hi0)

theorem cumulative_exact (m k : ℕ) :
    (k:ℝ)*cumulative m k - (∑ j ∈ range k, cumulative m j) -
      ∑ j ∈ range (k-m), cumulative m j = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,show cumulative m (k+1) = cumulative m k + family m (k+1)
      from sum_range_succ _ _]
    have he := (family_law m).2 (k+1)
    by_cases h : m ≤ k
    · rw [show k+1-m=k-m+1 by omega, sum_range_succ]
      rw [show k+1-m=k-m+1 by omega] at he
      change ((k+1:ℕ):ℝ)*family m (k+1) = cumulative m (k-m) at he
      push_cast at he ⊢
      linarith
    · rw [show k+1-m=0 by omega, sum_range_zero] at he ⊢
      rw [show k-m=0 by omega,sum_range_zero] at ih
      push_cast at he ⊢
      linarith

theorem cumulative_mesh {m : ℕ} (hm : 0 < m) (k : ℕ) {w : ℝ → ℝ} (hw : Equation w) :
    |cumulative m k - grid m (k+1) * w (grid m (k+1))| ≤ grid m (k+1)/m := by
  have hr : (0:ℝ) < m := by exact_mod_cast hm
  have he : ((m+k+1:ℕ):ℝ) = grid m (k+1) * m := by
    unfold grid
    rw [add_mul,div_mul_cancel₀ _ hr.ne']
    push_cast
    ring
  have hp : 0 < grid m (k+1) := zero_lt_one.trans_le grid_ge
  have h := uniform_mesh hw.control hm ((family_law m).scaled hm) k
  rw [cumulative_shift,he,mul_assoc,← mul_sub,abs_mul,abs_of_pos hp]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h hp.le

theorem cumulative_major {m k : ℕ} (hm : 18 ≤ m) (hk : m ≤ k)
    {w : ℝ → ℝ} (hw : Equation w) :
    cumulative m k ≤ 3*(k:ℝ)/m := by
  have h0 : (18:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < m := by linarith
  have hs : grid m (k+1) ≤ (5/2)*(k:ℝ)/m := by
    unfold grid
    push_cast
    field_simp
    linarith
  have hb := (abs_le.mp (cumulative_mesh (by omega : 0 < m) k hw)).2
  have hl := (abs_le.mp (hw.control.bounded (grid m (k+1)) grid_ge)).2
  have hg : 0 ≤ grid m (k+1) := zero_le_one.trans grid_ge
  have hh : grid m (k+1)/m ≤ grid m (k+1)/5 := by
    apply div_le_div_of_nonneg_left hg (by norm_num)
    linarith
  simp only [div_eq_mul_inv] at hs hh hb ⊢
  linarith [mul_le_mul_of_nonneg_left hl hg]

theorem squares (k : ℕ) : 3*(∑ j ∈ range k, (j:ℝ)^2) ≤ (k:ℝ)^3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem comparison {D : ℕ → ℝ} {m : ℕ} (hd : Renewal D m) (hm : 18 ≤ m)
    {w : ℝ → ℝ} (hw : Equation w) (k : ℕ) :
    |D k - cumulative m k| * (m:ℝ)^3 ≤ 72*(k:ℝ)^2 := by
  have hm' : (18:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases le_or_gt k m with h|h
    · rw [hd.1 _ h, cumulative_first _ _ h, sub_self,abs_zero,zero_mul]
      positivity
    have hk : (m:ℝ) ≤ k := by exact_mod_cast h.le
    have hk' : (0:ℝ) < k := by linarith
    have partial_sum (n : ℕ) (hn : n ≤ k) :
        |(∑ j ∈ range n, D j) - ∑ j ∈ range n, cumulative m j| * (m:ℝ)^3 ≤
          24*(k:ℝ)^3 := by
      rw [← sum_sub_distrib]
      apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ (m:ℝ)^3)).trans
      rw [sum_mul]
      have h0 := sum_le_sum (s:=range n) (fun j hj => ih j (lt_of_lt_of_le (mem_range.mp hj) hn))
      apply h0.trans
      rw [← mul_sum]
      have h1 : (n:ℝ)^3 ≤ (k:ℝ)^3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hn) _
      linarith [squares n]
    let e := |D k - cumulative m k|
    have hs : (k:ℝ)*e*(m:ℝ)^3 ≤ 3*D k*(m:ℝ)^3 + 48*(k:ℝ)^3 := by
      have h1 := hd.2 k
      have h2 := cumulative_exact m k
      have ht := partial_sum k le_rfl
      have hu := partial_sum (k-m) (Nat.sub_le _ _)
      unfold e
      rw [← abs_of_pos hk', ← abs_mul, abs_of_pos hk', ← abs_of_pos (by positivity : (0:ℝ)<(m:ℝ)^3),
        ← abs_mul, abs_of_pos (by positivity : (0:ℝ)<(m:ℝ)^3)]
      have hh := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ (m:ℝ)^3)
      have eq := congrArg (fun x : ℝ => x * (m:ℝ)^3) h2
      rw [← abs_of_pos (by positivity : (0:ℝ)<(m:ℝ)^3), ← abs_mul] at ht hu hh
      rw [abs_of_pos (by positivity : (0:ℝ)<(m:ℝ)^3)] at hh
      rw [abs_le] at ht hu hh ⊢
      constructor <;> linarith
    have hc : cumulative m k*(m:ℝ) ≤ 3*(k:ℝ) := (le_div_iff₀ hp).mp (cumulative_major hm h.le hw)
    have hb := mul_le_mul_of_nonneg_right hc (sq_nonneg (m:ℝ))
    have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hk 2) hk'.le
    have hv : D k ≤ cumulative m k + e := by
      unfold e
      linarith [le_abs_self (D k - cumulative m k)]
    have hx := mul_le_mul_of_nonneg_right hv (by positivity : (0:ℝ) ≤ (m:ℝ)^3)
    have hy := mul_le_mul_of_nonneg_right (by linarith : (18:ℝ) ≤ k)
      (mul_nonneg (abs_nonneg (D k-cumulative m k)) (by positivity : (0:ℝ) ≤ (m:ℝ)^3))
    apply le_of_mul_le_mul_left _ hk'
    unfold e at hs hx
    linarith [show (0:ℝ) ≤ (k:ℝ)^3 by positivity]

end
end Erdos708.Mertens
