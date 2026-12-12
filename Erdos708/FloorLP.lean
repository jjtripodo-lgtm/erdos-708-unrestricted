module
public import Erdos708.FloorAll

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

variable {ι : Type*}

/-- Use two atom types, floor and its integrated triangle. -/
def atom (b : Bool) (k : ℝ) := if b then triK k else floorK k
def slope (b : Bool) (k : ℝ) : ℝ := if b then 1/(2*k) else 1/k
def bias (log : ℝ → ℝ) (b : Bool) (k : ℝ) : ℝ :=
  if b then (-log k/2 -3/4)/k else (-log k-1)/k

structure Mix (ι : Type*) where
  cells : Finset ι
  isTri : ι → Bool
  width : ι → ℝ
  coeff : ι → ℝ
  admissible : ∀ i ∈ cells, 1 ≤ width i

namespace Mix
variable (P : Mix ι)
def eval (t : ℝ) : ℝ := ∑ i ∈ P.cells, P.coeff i * atom (P.isTri i) (P.width i) t
def linear : ℝ := ∑ i ∈ P.cells, P.coeff i * slope (P.isTri i) (P.width i)
def offset (log : ℝ → ℝ) : ℝ := ∑ i ∈ P.cells, P.coeff i * bias log (P.isTri i) (P.width i)
def mass : ℝ := ∑ i ∈ P.cells, |P.coeff i|
end Mix

variable {a l : ℕ → ℝ} {X : ℝ} {log : ℝ → ℝ} {x τ : ℝ}

/-- Atomic factorial error inputs. -/
structure FactorialControl (l : ℕ → ℝ) (log : ℝ → ℝ) (X x τ : ℝ) : Prop where
  floor : ∀ k : ℝ, 1 ≤ k → |L l (X/k)/X - (x-log k-1)/k| ≤ τ
  tri : ∀ k : ℝ, 1 ≤ k → |J l (X/k)/X - ((x-log k)/2-3/4)/k| ≤ τ

theorem atom_bound (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n) (hx : 0 < X)
    (hc : FactorialControl l log X x τ) (b : Bool) {k : ℝ} (hk : 1 ≤ k) :
    |T a X (atom b k) - (x*slope b k+bias log b k)| ≤ τ := by
  cases b
  · simp only [atom, Bool.false_eq_true, ↓reduceIte, slope, bias]
    rw [T_floor h hk hx.le, show x*(1/k)+(-log k-1)/k=(x-log k-1)/k by ring]
    exact hc.floor k hk
  simp only [atom, ↓reduceIte, slope, bias]
  rw [T_triangle h hk hx, show x*(1/(2*k))+(-log k/2-3/4)/k=((x-log k)/2-3/4)/k by ring]
  exact hc.tri k hk

theorem T_eval (P : Mix ι) :
    T a X P.eval = ∑ i ∈ P.cells, P.coeff i * T a X (atom (P.isTri i) (P.width i)) := by
  unfold T Mix.eval
  simp only [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro n _
  ring

theorem T_cost (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n) (hx : 0 < X)
    (hc : FactorialControl l log X x τ) (P : Mix ι) (σ : ℝ) (hs : |σ| ≤ 1) :
    σ*(T a X P.eval - x*P.linear - P.offset log) ≤ P.mass * τ := by
  rw [T_eval]
  unfold Mix.linear Mix.offset Mix.mass
  rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  let e := T a X (atom (P.isTri i) (P.width i)) -
    (x*slope (P.isTri i) (P.width i)+bias log (P.isTri i) (P.width i))
  have he : |e| ≤ τ := atom_bound h hx hc _ (P.admissible i hi)
  calc
    _ = σ * (P.coeff i * e) := by dsimp [e]; ring
    _ ≤ |σ * (P.coeff i * e)| := le_abs_self _
    _ ≤ |P.coeff i| * τ := by
      rw [abs_mul, abs_mul]
      apply (mul_le_mul_of_nonneg_right hs (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

theorem T_diff (f g : ℝ → ℝ) (σ : ℝ) :
    T a X (fun t => σ*(f t-g t)) = σ*(T a X f-T a X g) := by
  unfold T
  rw [← sum_sub_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Semantic LP transfer: signed one-sided pointwise certificate plus
the elementary factorial bounds imply the global prime-sum estimate. -/
theorem LP (h : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = l n) (hx : 0 < X)
    (hc : FactorialControl l log X x τ) (P : Mix ι) {σ B m e d : ℝ}
    (hs : |σ| ≤ 1) (ha : ∀ n, 0 ≤ a n) (hmass : MassBound a B)
    (hm : 1 ≤ m) (he : 0 ≤ e) (hd : 0 ≤ d)
    {f : ℝ → ℝ} (hl : LocalBound m e d (fun t => σ*(f t-P.eval t))) :
    σ*(T a X f-x*P.linear) ≤ σ * P.offset log + P.mass*τ + B*(e+d/m) := by
  have h₁ := T_cost h hx hc P σ hs
  have h₂ := two_cells ha hmass hm he hd hx hl
  rw [T_diff] at h₂
  linarith only [h₁,h₂]

end
end Erdos708.FloorKernels
