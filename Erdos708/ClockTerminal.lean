module
public import Erdos708.ClockGradient
public import Erdos708.ClockTerminalBase
public import Erdos708.SlimClockPayment

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section

namespace Delay
variable {g f : ℝ → ℝ} {t z y : ℝ}

theorem low_corner (B : GridBounds g f) {n : ℕ} (hn : 804 ≤ n) (hn' : n < 1321)
    (hk : (kl:ℝ) ≤ S*g 2) (hz : z ≤ 1) (hy : 0 ≤ y)
    (ht : 2+(z+y) ≤ grid (n+1)) :
    138/100*z+9/10*y ≤ grid n * (g 2-g (grid n)) := by
  have h0 := span_elim terminal_pass.1 hn hn'
  unfold shortCell at h0
  dsimp only at h0
  have h1 : 100*n*D1 n + S*(if n < 1200 then 138*(n+1-800)
      else 138*400+90*(n+1-1200)) ≤ 100*n*kl := of_decide_eq_true h0
  have hg : (S:ℝ)*g (grid n) ≤ D1 n := (B.minus _ (by omega)).2
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hg hn0
  have h3 := mul_le_mul_of_nonneg_left hk hn0
  unfold grid at ht
  push_cast at ht
  have h4 := mul_le_mul_of_nonneg_left ht Spos.le
  apply le_of_mul_le_mul_left _ Spos
  rw [show grid n * (g 2-g (grid n)) =
      (n:ℝ)/400 * (g 2-g (grid n)) from rfl]
  split at h1
  · have hcast := (show
        ((↑(100*n*D1 n + S*(138*(n+1-800)):ℕ)):ℝ) ≤ (↑(100*n*kl:ℕ):ℝ)
        from by exact_mod_cast h1)
    rw [Nat.cast_add,Nat.cast_mul S,Nat.cast_mul 138,
      Nat.cast_sub (by omega : 800 ≤ n+1)] at hcast
    push_cast at hcast
    -- For this branch the nonnegative extra shift has coefficient 0.9 instead of 1.38.
    linarith only [hcast,h2,h3,h4,mul_nonneg Spos.le hy]
  · have hcast := (show
        ((↑(100*n*D1 n + S*(138*400+90*(n+1-1200)):ℕ)):ℝ) ≤ (↑(100*n*kl:ℕ):ℝ)
        from by exact_mod_cast h1)
    rw [Nat.cast_add,Nat.cast_mul S,Nat.cast_add,Nat.cast_mul 90,
      Nat.cast_sub (by omega : 1200 ≤ n+1)] at hcast
    push_cast at hcast
    linarith only [hcast,h2,h3,h4,mul_le_mul_of_nonneg_left hz Spos.le]

theorem compact_terminal (P : Delay g f) (B : GridBounds g f)
    (hk : (kl:ℝ) ≤ S*g 2) (hk' : S*g 2 ≤ kh) :
    Compact.Terminal g f correction (g 2) where
  hcap := fun t ↦ ⟨(correction_pos t).le,correction_bound t⟩
  long := fun t h ↦ ⟨P.three B h,correction_moment t⟩
  short := by
    intro t z y hz hz' hy _ ht ht'
    have ht0 : 2 ≤ t := by linarith
    rcases le_or_gt t (201/100) with hs | hs
    · have h57 : g 2 ≤ 57/100 := by
        have hh : 100*(kh:ℝ) ≤ 57*S := by exact_mod_cast terminal_pass.2.2
        apply le_of_mul_le_mul_left _ Spos
        linarith only [hh,hk']
      linarith only [P.two_band h57 ht0 hs,ht,hy]
    obtain ⟨n,hn,_,hl,hu⟩ := locate
      (show grid 804 ≤ t by norm_num [grid]; linarith) (show t < 9 by linarith)
    have hn' : n < 1321 := by
      by_contra! h
      have h1 : 33/10 < grid n :=
        lt_of_lt_of_le (show 33/10 < grid 1321 by norm_num [grid]) (grid_mono h)
      linarith
    have h2 : 2 ≤ grid n :=
      (show (2:ℝ) ≤ grid 804 by norm_num [grid]).trans (grid_mono hn)
    exact (low_corner B hn hn' hk hz' hy (ht.trans hu.le)).trans
      (mul_le_mul hl (sub_le_sub_left (P.lower_mono _ _ hl) _)
        (sub_nonneg.mpr (P.lower_mono _ _ h2)) (by linarith))

end Delay
end
end Erdos708.ProductClock
