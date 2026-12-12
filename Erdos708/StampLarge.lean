module
public import Erdos708.RampRawData
public import Erdos708.MangoldtPowers
public import Erdos708.ElementaryPiCounts

@[expose] public section

set_option warningAsError true
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp Erdos708.FloorKernels Erdos708.ElementaryPi
open Finset ArithmeticFunction
noncomputable section

def psi (n : ℕ) := ∑ d ∈ Icc 1 n, vonMangoldt d
def budget (n : ℕ) := (n.primeCounting:ℝ) * Real.log n

theorem psi_step (n : ℕ) :
    psi (n+1) = psi n + vonMangoldt (n+1) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext a
    simp only [mem_insert,mem_Icc]
    omega
  rw [psi,psi,h,sum_insert (by simp),add_comm]

/-- All powers of one prime spend at most one full logarithm. -/
theorem psi_le {n : ℕ} (hn : 0 < n) : psi n ≤ budget n := by
  have h := mangoldt_stamps n (fun _ ↦ 1)
  simp only [mul_one] at h
  have he : primeList n = ProductClock.below n := by
    unfold primeList ProductClock.below
    rw [Nat.floor_natCast]
    ext p
    simp only [mem_filter,mem_Icc,mem_range]
    exact ⟨fun h ↦ ⟨by omega,h.2⟩,fun h ↦ ⟨⟨h.2.one_le,by omega⟩,h.2⟩⟩
  unfold psi budget
  rw [h,←pc_eq,ProductClock.Recip.pc,←he,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  have hp' := (mem_filter.mp hp).2
  have hs : (p:ℝ)^p.log n ≤ n := by exact_mod_cast Nat.pow_log_le_self p hn.ne'
  have hx := Real.log_le_log (pow_pos (by exact_mod_cast hp'.pos : (0:ℝ) < p) _) hs
  rw [Real.log_pow] at hx
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  simpa using hx

variable {γ : ℝ}

theorem psi_band (C : FloorCertificate Real.log γ) {n : ℕ} (hn : 250000 ≤ n) :
    916/1000*n ≤ psi n ∧ psi n ≤ 1081/1000*n := by
  have h := (mangoldt_floor C (X:=(n:ℝ)) (by exact_mod_cast hn)).2.2
  simp only [rows,Nat.floor_natCast] at h
  unfold psi
  constructor <;> linarith only [h.1,h.2]

private theorem step_pc (n : ℕ) :
    (n+1).primeCounting = n.primeCounting + if (n+1).Prime then 1 else 0 := by
  change Nat.count Nat.Prime ((n+1)+1) = Nat.count Nat.Prime (n+1) + if (n+1).Prime then 1 else 0
  rw [Nat.count_succ]

theorem gap_step {n : ℕ} (hn : 0 < n)
    (hc : (n.primeCounting:ℝ) ≤ (n:ℝ)/5) :
    budget (n+1) - psi (n+1) ≤ budget n - psi n + 1/5 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_le_sub_one_of_pos (show 0 < ((n+1:ℕ):ℝ)/n by positivity)
  rw [Real.log_div (by positivity) hp.ne'] at hl
  have haux : ((n+1:ℕ):ℝ)/n-1 = 1/(n:ℝ) := by push_cast;field_simp;ring
  rw [haux] at hl
  have hh := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n.primeCounting)
  have ha : (n.primeCounting:ℝ)*(1/n) ≤ 1/5 := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ hp]
    linarith
  unfold budget
  rw [psi_step,step_pc]
  split
  · rename_i h
    rw [vonMangoldt_apply_prime h,Nat.cast_add,Nat.cast_one]
    linarith only [hh,ha]
  · rw [Nat.add_zero]
    linarith only [hh,ha,show 0 ≤ vonMangoldt (n+1) from vonMangoldt_nonneg]

theorem large_upper (C : FloorCertificate Real.log γ)
    (log1000 : 65/10 ≤ Real.log 1000)
    (finite : ∀ n : ℕ, 1000 ≤ n → n ≤ 250000 → budget n ≤ 13/10*n)
    {n : ℕ} (hn : 1000 ≤ n) :
    budget n - psi n ≤ (n:ℝ)/5 + 1300 ∧ budget n ≤ 13/10*n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := finite 1000 le_rfl (by decide)
    have h0 : 0 ≤ psi 1000 := sum_nonneg (fun _ _ ↦ vonMangoldt_nonneg)
    refine ⟨?_,h⟩
    norm_num only [Nat.cast_ofNat] at h ⊢
    linarith
  | succ n hn ih =>
    have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
    have hh := log1000.trans (Real.log_le_log (by norm_num) hn')
    have hx : (n.primeCounting:ℝ) ≤ (n:ℝ)/5 := by
      have hu := ih.2
      unfold budget at hu
      linarith only [hu,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n.primeCounting)]
    have hgap : budget (n+1) - psi (n+1) ≤ ((n+1:ℕ):ℝ)/5 + 1300 := by
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [gap_step (by omega : 0 < n) hx,ih.1]
    refine ⟨hgap,?_⟩
    rcases le_total (n+1) 250000 with h|h
    · exact finite _ (by omega) h
    · linarith only [hgap,(psi_band C h).2,show (250000:ℝ) ≤ (n+1:ℕ) by exact_mod_cast h]

end
end Erdos708.Stamps
