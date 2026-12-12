module
public import Erdos708.ClockCellArithmetic

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section

theorem loss_bound {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {i : Bool} {n : ℕ} {s t : ℝ} (hn : start i ≤ n) (hn' : n < 3600)
    (ht : grid n ≤ t) (ht' : t < grid (n+1))
    (hlo : t-1-15/1000 ≤ s) (hhi : s ≤ t-1) (hs : leftEnd (!i) ≤ s) :
    slope g f (!i) s ≤ (loss i n:ℝ)/S := by
  by_cases ha : start (!i) ≤ n-406
  · have h1 : 406 ≤ n := by cases i <;> norm_num [start] at ha <;> omega
    have h2 : grid (n-406) ≤ s := by
      unfold grid at *
      rw [Nat.cast_sub h1]
      push_cast
      linarith only [ht,hlo]
    have hl : loss i n = grad (!i) (n-406) up D1 A1 := by
      cases i
      · simp [loss]
      · change 800 ≤ n-406 at ha
        simp [loss,not_lt_of_ge ha]
    rw [hl]
    apply (le_div_iff₀ Spos).mpr
    rw [mul_comm]
    have h3 := (start_eq _).symm.le.trans (grid_mono ha)
    exact (mul_le_mul_of_nonneg_left (P.slope_mono h3 h2) Spos.le).trans
      (gradient P B ha (by omega)).2
  · cases i
    · change 800 ≤ n at hn
      change ¬ 380 ≤ n-406 at ha
      omega
    · change 2 ≤ s at hs
      change ¬ 800 ≤ n-406 at ha
      have h3 : 800 ≤ n+1-G := by
        by_contra! h
        have h4 : n+1 ≤ 1200 := by unfold G at h; omega
        have h5 : grid (n+1) ≤ 3 :=
          (grid_mono h4).trans (by norm_num [grid])
        linarith only [hs,hhi,ht',h5]
      have hl : loss true n = S := by
        simp [loss,Nat.lt_of_not_ge ha,h3]
      rw [hl,div_self Spos.ne']
      exact (P.slope_mono (i := false) (t := 2) le_rfl hs).trans P.slope_top.le

theorem compact_gain {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    {i : Bool} {t : ℝ} (ht : leftEnd i ≤ t) (ht' : t < 9) :
    CompactGain g f i t := by
  obtain ⟨n,hn,hn',hl,hu⟩ := locate ((start_eq i).le.trans ht) ht'
  exact ⟨(loss i n:ℝ)/S,div_nonneg (by positivity) Spos.le,
    fun _ h1 h2 h3 ↦ loss_bound P B hn hn' hl hu h1 h2 h3,
    cell_lift P B hn hn' hl hu⟩

end
end Erdos708.ProductClock
