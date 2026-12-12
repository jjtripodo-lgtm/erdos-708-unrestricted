module
/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

Alternative Formal Conjectures draft PR #4388,
commit 98632703f5b9734c92453606a680af11011a035c.
The namespace separates its differently shaped HasCoveringSize from
the #8104 declaration copied under Erdos708.
-/
public import Erdos708.DeepMind708Bridge

@[expose] public section


set_option warningAsError true
namespace Erdos708.FC4388Draft

def HasCoveringSize (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
    ∀ m : ℕ, 0 < m →
      ∃ B ⊆ Finset.Ico m (m + A.sup id), B.card ≤ k ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b

def IsMinCoveringSize (g : ℕ → ℕ) : Prop :=
  ∀ n, IsLeast {k | HasCoveringSize n k} (g n)

theorem window_eq_Ico (start length : ℕ) :
    Erdos708.window start length = Finset.Ico (start + 1) (start + 1 + length) := by
  ext x
  simp only [Erdos708.window, Finset.mem_Icc, Finset.mem_Ico]
  omega

theorem coveringSize_iff (n k : ℕ) :
    HasCoveringSize n k ↔ Erdos708.HasCoveringSize n k := by
  constructor
  · intro h A hcard hA start
    rw [Erdos708.HasProductCover, window_eq_Ico]
    exact h A hcard hA (start+1) (Nat.succ_pos _)
  · intro h A hcard hA m hm
    obtain ⟨B,hB,hcardB,hdiv⟩ := h A hcard hA (m-1)
    have hwin : Erdos708.window (m-1) (A.sup id) = Finset.Ico m (m+A.sup id) := by
      rw [window_eq_Ico, show m - 1 + 1 = m by omega]
    exact ⟨B,hwin ▸ hB,hcardB,hdiv⟩

/-- Both drafts describe the same minimum. Existence here follows
from our own candidate bound; no external uniform covering theorem is imported. -/
theorem g_isMinCoveringSize_of_sieve (hrough : Double.Problem.RoughComparison) :
    IsMinCoveringSize Erdos708.g := by
  intro n
  let S : Set ℕ := {k : ℕ | Erdos708.HasCoveringSize n k}
  have htop : 2*n ∈ S := by
    intro A hcard hA start
    simpa only [hcard] using formalConjectures_cover_of_sieve hrough A hA start
  refine ⟨(coveringSize_iff n _).mpr (Nat.sInf_mem ⟨2*n, htop⟩), ?_⟩
  intro k hk
  exact Nat.sInf_le ((coveringSize_iff n k).mp hk)

/-- The exact conclusion of proposed `erdos_708.parts.ii` in PR #4388. -/
theorem parts_ii_of_sieve (hrough : Double.Problem.RoughComparison) :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g →
    ∀ n, g n ≤ 2 * n := by
  intro g hg n
  apply (hg n).2
  apply (coveringSize_iff n _).mpr
  intro A hcard hA start
  simpa only [hcard] using formalConjectures_cover_of_sieve hrough A hA start


end Erdos708.FC4388Draft
