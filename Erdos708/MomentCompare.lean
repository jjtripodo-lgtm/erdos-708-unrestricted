module
public import Erdos708.MomentTerminal

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock.Moment.CorrectBound

/-- Compare the signed and positive intervals, using only the source-side
count estimates and the signed-error theorem. All counts are cast to ℝ. -/
theorem compare {g f L : ℝ → ℝ} {a e x K N w κ z target source need : ℝ}
    {E : ℝ → ℝ → ℝ}
    (B : CorrectBound g f L K a E) (D : Delay g f) (P : Terminal g f correction κ)
    (r : Endpoint a x e) (hk : 0 ≤ K)
    (hN : 0 < N) (hw : 2*x ≤ w) (hL : L N = w+1/2)
    (ht : E z N = a*κ-target/N) (hu : E 1 N = a*κ-source/N)
    (hshort : w ≤ 3*x → w*(need/N) ≤ 26/10*(polyHalf (w/x-2)+(11/100-e)/x))
    (hlong : 3*x ≤ w → 63/100 ≤ w*((source-need)/N)) :
    need ≤ target := by
  have hw0 : 0 < w := by linarith [r.large]
  have htime : 2 ≤ phase (L N) a := by
    rw [hL]
    rcases le_total w (3*x) with hu|hu
    · exact (r.time_short hw hu).1
    · linarith only [r.long_time hu]
  have low := B.lower z N hN htime
  rw [ht,hL] at low
  have aux : w*(need/N) ≤ w*(target/N) := by
    rcases le_total w (3*x) with h1 | h1
    · have hp := r.short_gain D P hk hw h1
      have h2 := mul_le_mul_of_nonneg_left low hw0.le
      linarith only [hshort h1,hp,h2]
    · have hact : 19/20 ≤ phase (L N) a := by
        rw [hL]
        linarith only [r.long_time h1]
      have up := B.upper 1 N hN hact
      rw [hu,hL] at up
      have h2 := r.long_gap D P hk h1
      have h3 := hlong h1
      rw [sub_div] at h3
      linarith only [h2,h3,mul_le_mul_of_nonneg_left low hw0.le,
        mul_le_mul_of_nonneg_left up hw0.le]
  exact (div_le_div_iff_of_pos_right hN).mp (le_of_mul_le_mul_left aux hw0)

end Erdos708.ProductClock.Moment.CorrectBound

