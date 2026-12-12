module
public import Erdos708.MomentOffset

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels Finset
noncomputable section
def Energy (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) := Primitive a γ n + (Signed a γ n)^2/2
def Jump (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) := a n / n * (Signed a γ n - (a n / n)/2)
def Leak (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :=
  ∑ k ∈ (Ioc 250000 n).filter (fun k ↦ ¬k.Prime), Jump a γ k

theorem energy_form (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :
    Energy a γ n = ((∑ k ∈ Icc 1 n, a k/k) + γ)^2/2 -
      ∑ k ∈ Icc 1 n, a k/k * Real.log k := by
  unfold Energy Primitive Signed F E rows
  rw [Nat.floor_natCast]
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  ring

theorem jump_energy (a : ℕ → ℝ) (γ : ℝ) (n : ℕ) :
    Energy a γ (n+1) - Energy a γ n = Jump a γ (n+1) := by
  rw [energy_form,energy_form]
  unfold Jump Signed E rows
  rw [Nat.floor_natCast]
  simp only [sum_Icc_succ_top (Nat.succ_pos n)]
  ring

theorem jump_leak (a : ℕ → ℝ) (γ : ℝ) {n : ℕ} (hn : 250000 ≤ n) :
    Leak a γ (n+1) - Leak a γ n =
      if (n+1).Prime then 0 else Jump a γ (n+1) := by
  unfold Leak
  rw [sum_filter,sum_filter,sum_Ioc_succ_top hn]
  by_cases hp : (n+1).Prime <;> simp [hp]

/-- The running moment, including the inherited finite trajectory.
The prime-power correction exactly cancels every nonprime jump. -/
def trajectory (a : ℕ → ℝ) (γ : ℝ) (R : ℕ → ℝ) (n : ℕ) :=
  if n ≤ 250000 then R n else R 250000 + (Energy a γ n - Energy a γ 250000) - Leak a γ n

theorem trajectory_large (a : ℕ → ℝ) (γ : ℝ) (R : ℕ → ℝ) {n : ℕ}
    (hn : 250000 ≤ n) :
    trajectory a γ R n = R 250000 + (Energy a γ n - Energy a γ 250000) - Leak a γ n := by
  unfold trajectory
  split
  · rename_i h
    rw [le_antisymm h hn]
    simp [Leak]
  · rfl

theorem trajectory_next (a : ℕ → ℝ) (γ : ℝ) (R : ℕ → ℝ) {n : ℕ}
    (hn : 250000 ≤ n) :
    trajectory a γ R (n+1) = trajectory a γ R n +
      if (n+1).Prime then Jump a γ (n+1) else 0 := by
  rw [trajectory_large a γ R (hn.trans n.le_succ),trajectory_large a γ R hn]
  have h := jump_leak a γ hn
  by_cases hp : (n+1).Prime <;> simp [hp] at h ⊢ <;> linarith only [h,jump_energy a γ n]

end
end Erdos708.ProductClock.Moment
