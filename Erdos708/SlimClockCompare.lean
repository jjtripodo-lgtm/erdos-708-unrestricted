module
public import Erdos708.SlimClockPayment

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock.Compact.SignedBound

/-- Compare the signed and positive intervals, using only the source-side
count estimates and the signed-error theorem. All counts are cast to ℝ. -/
theorem compare {g f h L : ℝ → ℝ} {a b x p N w κ z target source need : ℝ}
    {E : ℝ → ℝ → ℝ}
    (B : SignedBound g f h L a E) (P : Terminal g f h κ) (r : PrimeStep a b x p)
    (hN : 0 < N) (hw : 2*x ≤ w) (hL : L N = w+1/5)
    (ht : E z N = a*κ-target/N) (hu : E 1 N = a*κ-source/N)
    (hshort : w ≤ 3*x → w*(need/N) ≤ 1235/1000*(w/x-2)+247/100*(1/x)^2)
    (hlong : 3*x ≤ w → 63/100 ≤ w*((source-need)/N)) :
    need ≤ target := by
  have hw0 : 0 < w := by linarith [r.logLarge]
  have low := B.lower z N hN
  rw [ht,hL] at low
  have aux : w*(need/N) ≤ w*(target/N) := by
    rcases le_total w (3*x) with h1 | h1
    · have hp := r.short_gain P hw h1
      have h2 := mul_le_mul_of_nonneg_left low hw0.le
      linarith only [hshort h1,hp,h2]
    · have hact : 19/20 ≤ time (L N) a := by
        rw [hL]
        linarith only [r.long_time h1]
      have up := B.upper 1 N hN hact
      rw [hu,hL] at up
      have h2 := r.long_gap P h1
      have h3 := hlong h1
      rw [sub_div] at h3
      linarith only [h2,h3,mul_le_mul_of_nonneg_left low hw0.le,
        mul_le_mul_of_nonneg_left up hw0.le]
  exact (div_le_div_iff_of_pos_right hN).mp (le_of_mul_le_mul_left aux hw0)

end Erdos708.ProductClock.Compact.SignedBound
