module
public import Erdos708.DeepMind708Spec
public import Erdos708.DoubleRoughOnly
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section


set_option warningAsError true
namespace Erdos708
open Finset Filter

/-- Translate the signed machine-checked selection result to the
upstream natural-number interval, preserving distinctness and product. -/
theorem formalConjectures_cover_of_sieve (hrough : Double.Problem.RoughComparison)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 2 ≤ a) (start : ℕ) :
    HasProductCover A start (2*A.card) := by
  let W := A.sup id
  have hW : ∀ a ∈ A, 0 < a ∧ a ≤ W :=
    fun a ha ↦ ⟨by have := hA a ha; omega, Finset.le_sup (f := id) ha⟩
  obtain ⟨B,hB,hcard,hdiv⟩ := Double.factorTwo_of_comparisons hrough
    Double.canonical_color_comparison A ((start:ℤ)+1) W hW
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat_inj.mp h⟩
  let C := (window start W).filter fun x ↦ e x ∈ B
  have hmap : C.map e = B := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hx).2
    · intro hy
      have hh := mem_Ico.mp (hB hy)
      have hy0 : 0 ≤ y := by omega
      have hf : e y.toNat = y := Int.toNat_of_nonneg hy0
      refine mem_map.mpr ⟨y.toNat,mem_filter.mpr ⟨?_,hf.symm ▸ hy⟩,hf⟩
      apply mem_Icc.mpr
      constructor <;> omega
  have hcardC : C.card ≤ 2 * A.card := by simpa [← hmap] using hcard
  refine ⟨C,filter_subset _ _,hcardC,?_⟩
  rw [← hmap,Finset.prod_map] at hdiv
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_prod] at hdiv
  rw [Nat.cast_prod, Nat.cast_prod]
  exact hdiv

/-- Exact conclusion of proposed Formal Conjectures
`erdos_708.variants.two_n`, with only the separately stated sieve premise. -/
theorem formalConjectures_two_n_of_sieve (hrough : Double.Problem.RoughComparison) :
    ∀ n : ℕ, g n ≤ 2 * n := by
  intro n
  apply Nat.sInf_le
  intro A hn hA start
  simpa only [hn] using formalConjectures_cover_of_sieve hrough A hA start

/-- Exact conclusion of the proposed main Formal Conjectures declaration `erdos_708`. -/
theorem formalConjectures_main_of_sieve (hrough : Double.Problem.RoughComparison) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ (2 + ε) * (n : ℝ) := by
  intro ε hε
  filter_upwards [] with n
  have h : (g n : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast formalConjectures_two_n_of_sieve hrough n
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]


end Erdos708
