module
public import Erdos708.BuchstabDiscrete
public import Erdos708.BuchstabMesh

@[expose] public section


/-!
A finite convolution proof of the Buchstab constant. The input for the exponential
is only its defining partial sums at −1/m; the clock constant is specified by the
limit of m times the product of those values through m. No improper integration.
-/

set_option warningAsError true

namespace Erdos708.Buchstab
open Finset
noncomputable section

theorem Law.scaled {m : ℕ} (hm : 0 < m) {a : ℕ → ℝ} (ha : Law m a) :
    Recurrence m (fun n => (m:ℝ)*a (m+n+1)) := by
  have hr : (0:ℝ) < m := by exact_mod_cast hm
  intro n
  have ht : (m:ℝ) * grid m (n+1) = ((m+n+1:ℕ):ℝ) := by
    unfold grid
    rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne']
    push_cast
    ring
  have hz : ∀ j : ℕ, a (j+1) = shift (fun i => a (m+i+1)) m j := by
    intro j
    by_cases hj : m ≤ j
    · rw [shift, ite_eq_left hj, Nat.add_sub_of_le hj]
    · have hx := ha.2 (j+1)
      rw [Nat.sub_eq_zero_of_le (by omega), sum_range_zero] at hx
      rw [shift, ite_eq_right hj]
      exact (mul_eq_zero.mp hx).resolve_left (by positivity)
  dsimp
  rw [ht, mul_left_comm, ha.2, show m+n+1-m=n+1 by omega,
    sum_range_succ', ha.1]
  have he : (∑ j ∈ range n, a (j+1)) = ∑ j ∈ range n, shift (fun i => a (m+i+1)) m j := sum_congr rfl (fun j _ => hz j)
  rw [he]
  rw [sum_shift, mul_add, mul_one, ← mul_sum, add_comm]

theorem coeff_decay {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 0 < k) :
    2 * |coeff m (k+1)| ≤ |coeff m k| := by
  have h := congrArg abs (coeff_succ hm k)
  rw [abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ ((m*(k+1):ℕ):ℝ) by positivity)] at h
  rw [← h, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show 2 ≤ m*(k+1) from (show 2 ≤ k+1 by omega).trans (Nat.le_mul_of_pos_left _ hm)))
    (abs_nonneg _)

theorem coeff_small {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 0 < k) :
    (k:ℝ) * |coeff m k| ≤ 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h := congrArg abs (coeff_succ hm k)
    rw [abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ ((m*(k+1):ℕ):ℝ) by positivity)] at h
    rw [mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show ((k+1:ℕ):ℝ) ≤ ((m*(k+1):ℕ):ℝ) by exact_mod_cast Nat.le_mul_of_pos_left _ hm)
      (abs_nonneg _))
    rw [h]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0, coeff]
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast h0
      exact (le_mul_of_one_le_left (abs_nonneg _) hk1).trans (ih h0)

/-- Any finite tail costs at most twice its first absolute coefficient. -/
theorem coeff_tail {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (∑ j ∈ range n, |coeff m (k+j)|) + 2 * |coeff m (k+n)| ≤
      2 * |coeff m k| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← Nat.add_assoc]
    linarith [coeff_decay hm (show 0 < k+n by omega)]

theorem coeff_total {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ k ∈ range n, |coeff m k| ≤ 3 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ']
    have h := coeff_tail hm (show 0 < 1 by omega) n
    have hl := coeff_small hm (show 0 < 1 by omega)
    rw [Nat.cast_one, one_mul] at hl
    have hp := abs_nonneg (coeff m (1+n))
    rw [show |coeff m 0| = 1 by simp [coeff]]
    simp_rw [Nat.add_comm 1] at h hp
    linarith

def Converges (a : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |a n - x| ≤ ε

theorem Converges.abs_le_one {a : ℕ → ℝ} {L : ℝ}
    (h : Converges a L) (hb : ∀ n, |a n| ≤ 1) : |L| ≤ 1 := by
  by_contra! h0
  obtain ⟨n,hn⟩ := h ((|L|-1)/2) (by linarith)
  have hc := hn n le_rfl
  rw [abs_sub_comm] at hc
  have hh := abs_add_le (L - a n) (a n)
  rw [sub_add_cancel] at hh
  linarith [hb n]


theorem conv_approx {m : ℕ} (hm : 0 < m) {a : ℕ → ℝ} {L δ : ℝ}
    (ha : ∀ n, |a n| ≤ 1) (hl : |L| ≤ 1) (hd : 0 ≤ δ)
    {N : ℕ} (hn : ∀ n, N ≤ n → |a n - L| ≤ δ)
    {K : ℕ} (hk : 0 < K) (n : ℕ) (h : N + m*K ≤ n) :
    |conv m a n - (∑ j ∈ range (n+1), coeff m j) * L| ≤ 3*δ + 4/(K:ℝ) := by
  have hkn : K ≤ n := (Nat.le_mul_of_pos_left _ hm).trans (by omega)
  let f := fun k => coeff m k * (shift a (m*k) n - L)
  have hp : |∑ k ∈ range K, f k| ≤ 3*δ := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (coeff_total hm K) hd)
    rw [sum_mul]
    apply sum_le_sum
    intro k hk'
    have hkm : m*k ≤ m*K := Nat.mul_le_mul_left _ (mem_range.mp hk').le
    unfold f
    rw [abs_mul, shift, ite_eq_left (by omega)]
    exact mul_le_mul_of_nonneg_left (hn _ (by omega)) (abs_nonneg _)
  have ht : |∑ k ∈ range (n+1-K), f (K+k)| ≤ 4/(K:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := (∑ k ∈ range (n+1-K), |coeff m (K+k)|)*2)
    · rw [sum_mul]
      apply sum_le_sum
      intro k _
      unfold f
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hb : |shift a (m*(K+k)) n| ≤ 1 := by
        unfold shift
        split
        · exact ha _
        · norm_num
      rw [sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      linarith
    · have hk' : (0:ℝ) < K := by exact_mod_cast hk
      have hs : |coeff m K| ≤ 1/(K:ℝ) := by
        rw [le_div_iff₀ hk', mul_comm]
        exact coeff_small hm hk
      have ht := coeff_tail hm hk (n+1-K)
      have hb := abs_nonneg (coeff m (K+(n+1-K)))
      rw [div_eq_mul_inv] at hs ⊢
      linarith
  have he : conv m a n - (∑ j ∈ range (n+1), coeff m j)*L =
      ∑ j ∈ range (n+1), f j := by
    rw [conv, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    exact (mul_sub _ _ _).symm
  rw [he, show n+1=K+(n+1-K) by omega, sum_range_add]
  exact (abs_add_le _ _).trans (add_le_add hp ht)

theorem Converges.conv_step {m : ℕ} (hm : 0 < m)
    {a : ℕ → ℝ} {L E : ℝ} (ha : ∀ n, |a n| ≤ 1)
    (hl : Converges a L) (he : Converges (fun n => ∑ j ∈ range n, coeff m j) E) :
    Converges (conv m a) (E*L) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hl (ε/8) (by positivity)
  obtain ⟨M,hM⟩ := he (ε/8) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (8/ε)
  have hk : (0:ℝ) < K := (by positivity : (0:ℝ) < 8/ε).trans hK
  have hk' : 4/(K:ℝ) < ε/2 := by
    rw [div_lt_iff₀ hk]
    linarith [(div_lt_iff₀ hε).mp hK]
  refine ⟨M+N+m*K,fun n hn => ?_⟩
  have hb := hl.abs_le_one ha
  have hc := conv_approx hm ha hb (by positivity) hN (by exact_mod_cast hk : 0 < K)
    n (by omega)
  apply (abs_sub_le _ ((∑ j ∈ range (n+1), coeff m j)*L) _).trans
  rw [← sub_mul, abs_mul]
  have hx := mul_le_mul (hM (n+1) (by omega)) hb (abs_nonneg _) (by positivity)
  dsimp at hx
  linarith

def value (E : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => E (m+1) * value E m

/-- E m is calibrated only by the defining series for exp(−1/m). -/
def Calibrated (E : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → Converges (fun n => ∑ j ∈ range n, coeff m j) (E m)

theorem family_limit {E : ℕ → ℝ} (he : Calibrated E) (m : ℕ) :
    Converges (family m) (value E m) := by
  induction m with
  | zero =>
    intro ε hε
    exact ⟨0,fun n _ => by simpa [family,value] using hε.le⟩
  | succ m ih =>
    exact Converges.conv_step (Nat.succ_pos m) (family_law m).abs_le_one ih (he _ (Nat.succ_pos m))


/-- The usual e^(−γ) calibration: m times the product of exp(−1/j), 1≤j≤m. -/
def EulerValue (κ : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, Calibrated E ∧ Converges (fun m => (m:ℝ)*value E m) κ

/-- Every forward ray contains points arbitrarily close to the clock constant. -/
theorem approaches {w V : ℝ → ℝ} (cw : Control w V) {κ : ℝ} (hc : EulerValue κ)
    (x ε : ℝ) (hε : 0 < ε) : ∃ t, x ≤ t ∧ |w t - κ| ≤ ε := by
  obtain ⟨E,he,hk⟩ := hc
  obtain ⟨M,hM⟩ := hk (ε/3) (by positivity)
  obtain ⟨k,hk'⟩ := exists_nat_gt (3/ε)
  let m := k+M
  have hmk : (3:ℝ)/ε < m := hk'.trans_le (by exact_mod_cast Nat.le_add_right k M)
  have hr : (0:ℝ) < m := (by positivity : (0:ℝ) < 3/ε).trans hmk
  have hm : 0 < m := by exact_mod_cast hr
  have hs : 1/(m:ℝ) < ε/3 := by
    rw [div_lt_iff₀ hr]
    linarith [(div_lt_iff₀ hε).mp hmk]
  obtain ⟨N,hN⟩ := family_limit he m (ε/3/m) (by positivity)
  obtain ⟨r,hr'⟩ := exists_nat_gt (x*m)
  let n := N+r
  have hx : x ≤ grid m (n+1) := by
    have ha : x*(m:ℝ) < ((n+1:ℕ):ℝ) := hr'.trans_le (by exact_mod_cast (show r ≤ n+1 by unfold n; omega))
    have hh := (lt_div_iff₀ hr).mpr ha
    unfold grid
    linarith
  refine ⟨grid m (n+1),hx,?_⟩
  have hd := uniform_mesh cw hm ((family_law m).scaled hm) n
  rw [abs_sub_comm] at hd
  have hf := hN (m+n+1) (by unfold n; omega)
  have hg : |(m:ℝ)*family m (m+n+1) - (m:ℝ)*value E m| ≤ ε/3 := by
    rw [← mul_sub, abs_mul, abs_of_pos hr, mul_comm]
    exact (le_div_iff₀ hr).mp hf
  have hp := hM m (by unfold m; omega)
  dsimp at hp hd
  apply (abs_sub_le _ ((m:ℝ)*family m (m+n+1)) _).trans
  have ht := abs_sub_le ((m:ℝ)*family m (m+n+1)) ((m:ℝ)*value E m) κ
  linarith

/-- Immediate quantitative convergence, without assuming existence of a limit. -/
theorem buchstab_bound {w V : ℝ → ℝ} (cw : Control w V)
    {κ : ℝ} (hc : EulerValue κ) {x : ℝ} (hx : 1 ≤ x) :
    |w x - κ| ≤ 1 - V x := by
  by_contra! h
  obtain ⟨t,ht,hh⟩ := approaches cw hc x ((|w x - κ| - (1-V x))/2) (by linarith)
  have hp := cw.varies x t hx ht
  have hb := cw.budget t (hx.trans ht)
  linarith [abs_sub_le (w x) (w t) κ]

end
end Erdos708.Buchstab
