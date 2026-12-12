module
public import Erdos708.VCore

@[expose] public section

set_option warningAsError true
namespace Erdos708.Elementary
open Finset Erdos708.Double.Problem Erdos708.ProductClock Erdos708.ProductClock.Recip
open scoped Classical
noncomputable section

variable {p n N : ℕ} {x y : ℝ} {L : ℝ → ℝ} {E : ℕ → ℝ}


/-- Discrete inputs from elementary floor estimates. E(n) denotes
the centered sum of Λ(d)/d through n, *not* a signed-window error. -/
structure Counts (L : ℝ → ℝ) (E : ℕ → ℝ) : Prop where
  upper : ∀ n : ℕ, 5 ≤ n → pc n * L n ≤ 13/10*n
  lower : ∀ n : ℕ, 27 ≤ n → 9/10*n ≤ pc n * L n
  bound : ∀ n : ℕ, 41 ≤ n → |E n| ≤ 11/100
  jumps : ∀ n : ℕ, 41 ≤ n →
    (if (n+1).Prime then L (n+1:ℕ)/(n+1:ℕ) else 0) ≤
      L (n+1:ℕ) - L n + E (n+1) - E n

theorem weights {Λ : ℕ → ℝ} {γ : ℝ}
    (nonneg : ∀ n, 0 ≤ Λ n) (prime : ∀ n : ℕ, n.Prime → Λ n = L n)
    (he : ∀ n : ℕ, 41 ≤ n → E n = (∑ d ∈ Icc 1 n, Λ d / d) - L n + γ)
    (n : ℕ) (hn : 41 ≤ n) :
    (if (n+1).Prime then L (n+1:ℕ)/(n+1:ℕ) else 0) ≤
      L (n+1:ℕ) - L n + E (n+1) - E n := by
  have eq : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [mem_insert,mem_Icc]
    omega
  rw [he _ (by omega),he _ hn,eq,sum_insert (by simp)]
  split
  · rename_i hp
    rw [prime _ hp]
    linarith
  · linarith [div_nonneg (nonneg (n+1)) (Nat.cast_nonneg (α:=ℝ) (n+1))]

namespace Counts
variable (H : Counts L E) (D : LogRules L)
include H D

theorem local_step (hn : 41 ≤ n) :
    hs (n+1) - hs n ≤ L (L (n+1:ℕ)) - L (L n) +
      (E (n+1)-11/100) / L (n+1:ℕ) - (E n-11/100) / L n := by
  have hn0 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hx := D.pos _ hn0
  have hle := D.mono (show 0 < (n:ℝ) by linarith) (show (n:ℝ) ≤ (n+1:ℕ) by simp)
  have hy := hx.trans_le hle
  have hh : hs (n+1) - hs n ≤ (L (n+1:ℕ) - L n + E (n+1) - E n)/L (n+1:ℕ) := by
    rw [le_div_iff₀ hy]
    apply le_trans _ (H.jumps n hn)
    unfold hs harmonic
    rw [below_step]
    split
    · rw [sum_insert (fresh n),add_sub_cancel_right]
      exact le_of_eq (by ring)
    · simp
  have hm := div_le_div_of_nonneg_left
    (sub_nonneg.mpr (abs_le.mp (H.bound n hn)).2) hx hle
  have hmain := (contrast D hx hy).1
  rw [sub_div,add_div] at hh
  rw [sub_div,sub_div] at hm
  rw [sub_div (E _),sub_div (E _)]
  linarith only [hh,hm,hmain]

theorem telescope (hp : 41 ≤ p) (hle : p ≤ n) :
    harmonic n - harmonic p ≤ L (L n) - L (L p) +
      (E n-11/100) / L n - (E p-11/100) / L p := by
  induction n, hle using Nat.le_induction with
  | base => linarith
  | succ n hn ih =>
    have h := H.local_step D (n := n) (by omega)
    unfold hs at h
    linarith only [h,ih]

theorem reciprocal (hp : 41 ≤ p) (hle : (p:ℝ) ≤ y) :
    harmonic y - harmonic p ≤ L (L y / L p) + (11/100-E p)/L p := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hn := (Nat.le_floor_iff (show 0 ≤ y by linarith)).mpr hle
  have hg : (p:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hn
  have hz := D.pos (⌊y⌋₊:ℝ) (by linarith)
  have hm := D.mono hz (D.mono (by linarith) (Nat.floor_le (by linarith)))
  have hh : (E ⌊y⌋₊-11/100) / L ⌊y⌋₊ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (abs_le.mp (H.bound _ (by omega))).2) hz.le
  have ht := H.telescope D hp hn
  rw [D.div (D.pos y (by linarith)) (D.pos p hp1),sub_div]
  rw [sub_div (E p)] at ht
  unfold harmonic
  rw [below_floor y]
  unfold harmonic at ht
  linarith only [hh,hm,ht]

end Counts

end
end Erdos708.Elementary

