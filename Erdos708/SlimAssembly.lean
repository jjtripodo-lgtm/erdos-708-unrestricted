module
public import Erdos708.SlimClockCells
public import Erdos708.SlimClockTail
public import Erdos708.SlimSeries

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock Erdos708.Double.Problem
noncomputable section

variable {κ B : ℝ} {L q r : ℝ → ℝ}

theorem at600 (X : Interpreted L (table 108)) :
    Envelope L 4 192 600 (fun j ↦ val ((table 108).F j))
      (fun j ↦ val ((table 108).U j)) (val (table 108).F8) (val (table 108).U8) := by
  have hh : (table 108).p = 599 := by decide
  apply X.env.skip (by rw [hh]; decide)
  intro n hn hn'
  rw [hh] at hn
  have he : n = 600 := by omega
  subst n
  exact fun hp ↦ (by decide : (2:ℕ) ≠ 600)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by decide))

theorem start_clock (D : LogRules L) (HL : TableLogs L)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (A : Compact.Profiles q r correction 2)
    (B' : Compact.Profiles r q correction (19/20))
    (init : ∀ t : ℝ, t < 2 → q t = κ) (Gd : GridBounds q r) :
    Compact.SignedBound q r correction (fun T ↦ L T + 1/5)
      (density 600 / κ) (error (density 600) 600) := by
  have X := interpreted_table D HL (by decide : 108 ≤ 108)
  have H := bracket X hk
  have he := at600 X
  have hκ := pos_of_mul_pos_right (kl_pos.trans_le hk.1) S_pos.le
  have hc := clockBoundary_pass
  simp only [clockBoundary,Bool.and_eq_true] at hc
  constructor
  · intro y T hT
    rcases lt_or_ge (time (L T+1/5) (density 600/κ)) 2 with ht|ht
    · apply le_trans (error_le _ _ _ _ hT)
      unfold charge
      rw [init _ ht,div_mul_cancel₀ _ hκ.ne']
      exact le_add_of_nonneg_right
        (mul_nonneg (pow_nonneg (div_pos (density_pos _) hκ).le _) (correction_pos _).le)
    have hw := H.nonneg ((by norm_num : (19:ℝ)/20 ≤ 2).trans ht)
    rcases lt_or_ge (4*L T) 192 with hg|hg
    · let j := ⌊4*L T⌋₊
      have hj : (j:ℝ) ≤ 4*L T := Nat.floor_le (by positivity)
      have hj' : j < 192 := by exact_mod_cast hj.trans_lt hg
      exact (he.cells j hj'.le y T hT (by simpa using hj)).1.trans
        (lower_cell H A Gd hw (Nat.lt_floor_add_one _) hj' ht)
    · apply boundary_tail H A (by linarith only [hg]) ht hc.2
      simpa using (he.tail y T hT (by simpa using hg)).1
  · intro y T hT ht
    have hw := H.nonneg ht
    rcases lt_or_ge (4*L T) 192 with hg|hg
    · let j := ⌊4*L T⌋₊
      have hj : (j:ℝ) ≤ 4*L T := Nat.floor_le (by positivity)
      have hj' : j < 192 := by exact_mod_cast hj.trans_lt hg
      exact (he.cells j hj'.le y T hT (by simpa using hj)).2.trans
        (upper_cell H B' Gd hw (Nat.lt_floor_add_one _) hj' ht)
    · apply boundary_tail H B' (by linarith only [hg]) ht hc.1.2
      simpa using (he.tail y T hT (by simpa using hg)).2

/-- Signed rough comparison reduced to two external prime estimates,
the classical log and profile inputs, and endpoint normalizations.
No hypothesis about any signed interval or grid calculation remains. -/
theorem rough_comparison (D : LogRules L) (J : LogSeries L)
    (Pr : PrimeEstimates L B) (E : Compact.Estimates κ L)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (A : Compact.Profiles q r correction 2)
    (B' : Compact.Profiles r q correction (19/20))
    (init : ∀ t : ℝ, t < 2 → q t = κ) (Gd : GridBounds q r)
    (term : Compact.Terminal q r correction κ) : RoughComparison := by
  have hl : TableLogs L := fun _ _ h3 h6 ↦ log_bounds J (by omega) (by omega)
  intro p hp N hw z
  rcases le_or_gt p 600 with h|h
  · exact small_cutoff D Pr hl hp h hw z
  · exact Compact.large_cutoff E D Pr A B' init term (start_clock D hl hk A B' init Gd)
      hp h hw z

end
end Erdos708.Slim
