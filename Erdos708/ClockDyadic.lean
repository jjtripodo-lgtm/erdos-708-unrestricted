module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
noncomputable section

/-- Integral-free trapezoid comparison, from monotone secant enclosures
and a two-sided midpoint chord estimate on all subintervals. -/
structure Band (F Y : ℝ → ℝ) (a b : ℝ) : Prop where
  sec : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
    (y-x)*Y y ≤ F x - F y ∧ F x - F y ≤ (y-x)*Y x
  mid : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
    0 ≤ Y x + Y y - 2*Y ((x+y)/2) ∧ Y x + Y y - 2*Y ((x+y)/2) ≤ (y-x)^2

def gap (F Y : ℝ → ℝ) (x y : ℝ) : ℝ := (y-x)*(Y x+Y y)/2 - (F x-F y)
def osc (Y : ℝ → ℝ) (x y : ℝ) : ℝ := (y-x)*(Y x-Y y)

namespace Band
variable {F Y : ℝ → ℝ} {a b : ℝ}

theorem dyadic (B : Band F Y a b) (n : ℕ)
    {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    -(osc Y x y) ≤ 2^n * gap F Y x y ∧
      2^n * (gap F Y x y - (y-x)^3/3) ≤ osc Y x y := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨hl,hu⟩ := B.sec x y hx hxy hy
    have h3 : 0 ≤ (y-x)^3 := pow_nonneg (sub_nonneg.mpr hxy) _
    unfold gap osc
    constructor <;> linarith only [hl,hu,h3]
  | succ n ih =>
    let m := (x+y)/2
    have h1 : x ≤ m := by unfold m; linarith only [hxy]
    have h2 : m ≤ y := by unfold m; linarith only [hxy]
    obtain ⟨l1,u1⟩ := ih hx h1 (h2.trans hy)
    obtain ⟨l2,u2⟩ := ih (hx.trans h1) h2 hy
    obtain ⟨h3,h4⟩ := B.mid x y hx hxy hy
    have hmul : 0 ≤ (2:ℝ)^n * (y-x) := mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
    have h5 := mul_nonneg hmul h3
    have h6 := mul_le_mul_of_nonneg_left h4 hmul
    rw [pow_succ]
    unfold gap osc at *
    unfold m at l1 l2 u1 u2
    exact ⟨by linarith only [l1,l2,h5],by linarith only [u1,u2,h6]⟩

theorem vanish {d L : ℝ} (h : ∀ n : ℕ, 2^n*d ≤ L) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (L/d) (show (1:ℝ) < 2 by norm_num)
  exact (not_lt_of_ge (h n)) ((div_lt_iff₀ hd).mp hn)

theorem trapezoid (B : Band F Y a b) (hab : a ≤ b) :
    0 ≤ gap F Y a b ∧ gap F Y a b ≤ (b-a)^3/3 := by
  have h := fun n ↦ B.dyadic n le_rfl hab le_rfl
  constructor
  · have h0 : -(gap F Y a b) ≤ 0 := by
      apply vanish (L := osc Y a b)
      intro n
      linarith only [(h n).1]
    linarith only [h0]
  · exact sub_nonpos.mp (vanish (L := osc Y a b) fun n ↦ (h n).2)

end Band
end
end Erdos708.ProductClock
