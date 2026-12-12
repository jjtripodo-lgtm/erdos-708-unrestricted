module
public import Mathlib.Data.Nat.Prime.Infinite
public import Erdos708.SlimClockSieve
public import Erdos708.PairCost

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}


def mass (L : ℝ → ℝ) (n : ℕ) := -L (density n)
def pc (n : ℕ) : ℝ := (below (n:ℝ)).card
def hs (n : ℕ) := harmonic (n:ℝ)

theorem one (D : LogRules L) : L 1 = 0 := by
  have h := D.mul (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
  rw [mul_one] at h
  linarith

theorem contrast (D : LogRules L) (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ L y - L x ∧ L y - L x ≤ (y-x)/x := by
  have h1 := D.tangent hx hy
  have h2 := D.tangent hy hx
  rw [sub_div,sub_div,div_self hy.ne',div_self hx.ne']
  constructor <;> linarith

theorem below_floor (x : ℝ) : below x = below (⌊x⌋₊:ℝ) := by
  unfold below
  rw [Nat.floor_natCast]

theorem below_step (n : ℕ) :
    below (n+1:ℕ) = if (n+1).Prime then insert (n+1) (below n) else below n := by
  unfold below
  rw [Nat.floor_natCast,Nat.floor_natCast,range_add_one,filter_insert]

theorem fresh (n : ℕ) : n+1 ∉ below n := by
  simp [below]

theorem step (D : LogRules L) (n : ℕ) :
    (n:ℝ) * (mass L (n+1) - mass L n) ≤ pc (n+1) - pc n ∧
    pc (n+1) - pc n ≤ ((n:ℝ)+1) * (mass L (n+1) - mass L n) ∧
    hs (n+1) - hs n ≤ mass L (n+1) - mass L n := by
  unfold mass pc hs harmonic
  rw [below_step,density]
  by_cases hp : (n+1).Prime
  · rw [ite_eq_left hp,ite_eq_left hp,card_insert_of_notMem (fresh n),sum_insert (fresh n)]
    push_cast
    have hu := density_pos (n+1)
    rw [density,ite_eq_left hp,Nat.cast_add,Nat.cast_one] at hu
    have hd := density_pos n
    have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from Nat.lt_of_succ_lt_succ hp.one_lt)
    let v := density n
    have hv : 0 < v := hd
    obtain ⟨h1,h2⟩ := contrast D hu hd
    have he1 : (v - (v-v/(n+1)))/v = 1/(n+1) := by field_simp; ring
    have he2 : (v - (v-v/(n+1)))/(v-v/(n+1)) = 1/n := by
      rw [div_eq_div_iff hu.ne' hn.ne']
      field_simp
      ring
    rw [he1] at h1
    rw [he2] at h2
    have hl := (div_le_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mp h1
    have hh := (le_div_iff₀ hn).mp h2
    constructor
    · linarith only [hh]
    constructor
    · linarith only [hl]
    · linarith only [h1]
  rw [ite_eq_right hp,ite_eq_right hp]
  simp

theorem harmonic_mass (D : LogRules L) (hle : x ≤ y) :
    harmonic y - harmonic x ≤ mass L ⌊y⌋₊ - mass L ⌊x⌋₊ := by
  have h : Monotone (fun n ↦ mass L n - hs n) :=
    monotone_nat_of_le_succ (by intro n; linarith [(step D n).2.2])
  have hh := h (Nat.floor_mono hle)
  unfold hs harmonic at *
  rw [below_floor x,below_floor y]
  linarith only [hh]


end
end Erdos708.ProductClock.Recip

