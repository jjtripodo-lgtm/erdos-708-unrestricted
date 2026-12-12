module
/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0

The four definition bodies mirror Formal Conjectures PR #8104,
commit 6933d7724cac36e49cf9d49e8863f6652ed52c00.  The module imports
only their prerequisites, not the upstream conjectures or placeholders.
-/
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Int.Interval

@[expose] public section


set_option warningAsError true
namespace Erdos708

def window (start length : ℕ) : Finset ℕ := Finset.Icc (start + 1) (start + length)

def HasProductCover (A : Finset ℕ) (start k : ℕ) : Prop :=
  ∃ B : Finset ℕ, B ⊆ window start (A.sup id) ∧ B.card ≤ k ∧
    (∏ a ∈ A, a) ∣ ∏ b ∈ B, b

def HasCoveringSize (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ start : ℕ,
    HasProductCover A start k

noncomputable def g (n : ℕ) : ℕ := sInf {k : ℕ | HasCoveringSize n k}

end Erdos708
