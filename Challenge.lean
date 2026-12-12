/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Int.Interval

/-!
# Erdős Problem 708: unrestricted product covers

For every set of n distinct natural numbers at least two and every block of
max(A) consecutive positive integers, some subset of at most 2n positions
has product divisible by the product of A. We also state the bound on the
least uniform size. The direct covering theorem guarantees that the set
used to define this least size is nonempty, even at n = 0.

The four definitions below are copied from Formal Conjectures PR #8104,
commit 6933d7724cac36e49cf9d49e8863f6652ed52c00, file
FormalConjectures/ErdosProblems/708.lean. The imports, documentation, and
the two Challenge declarations are specific to this comparison.
-/

@[expose] public section

namespace Erdos708

def window (start length : ℕ) : Finset ℕ := Finset.Icc (start + 1) (start + length)

def HasProductCover (A : Finset ℕ) (start k : ℕ) : Prop :=
  ∃ B : Finset ℕ, B ⊆ window start (A.sup id) ∧ B.card ≤ k ∧
    (∏ a ∈ A, a) ∣ ∏ b ∈ B, b

def HasCoveringSize (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ start : ℕ,
    HasProductCover A start k

noncomputable def g (n : ℕ) : ℕ := sInf {k : ℕ | HasCoveringSize n k}

namespace Unrestricted

/-- A cover exists with at most twice as many positions as moduli. -/
theorem cover (n : ℕ) : Erdos708.HasCoveringSize n (2*n) := by sorry

/-- The least uniform covering size is at most twice the number of moduli. -/
theorem two_n (n : ℕ) : Erdos708.g n ≤ 2*n := by sorry

end Unrestricted
end Erdos708
