module
public import Erdos708.ClockSampling

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
noncomputable section

def leftEnd (i : Bool) : ℝ := if i then 19/20 else 2
def start (i : Bool) : ℕ := if i then 380 else 800
def level (g f : ℝ → ℝ) (i : Bool) := if i then f else g

/-- Magnitude of the derivative on the active interval, extended by
zero below the lower-profile cap. -/
def slope (g f : ℝ → ℝ) (i : Bool) (t : ℝ) : ℝ :=
  if !i ∧ t < 2 then 0 else (level g f i t + level g f (!i) (t-1))/t

/-- Classical delay properties only. The supporting-line condition is
on each active interval, with no assumption across the lower cap. -/
structure Delay (g f : ℝ → ℝ) : Prop where
  lower_pos : ∀ t, 0 < g t
  upper_pos : ∀ t, 19/20 ≤ t → 0 < f t
  lower_mono : ∀ u v, u ≤ v → g v ≤ g u
  upper_mono : ∀ u v, 19/20 ≤ u → u ≤ v → f v ≤ f u
  cap : ∀ t, t ≤ 2 → g t = g 2
  first : ∀ t, 19/20 ≤ t → t ≤ 3 → f t + g (t-1) = 2/t
  slope_two : g 2 + f 1 = 2
  right : ∀ i t, leftEnd i ≤ t → falls (level g f i) t (slope g f i t)
  support : ∀ i u v, leftEnd i ≤ u → u ≤ v →
      level g f i u ≤ level g f i v + (v-u)*slope g f i u
  tail : ∀ t : ℝ, 2 ≤ t → t*(g t + f t) ≤ g (t-1) + f (t-1)

theorem start_eq (i : Bool) : grid (start i) = leftEnd i := by
  cases i <;> norm_num [grid,start,leftEnd]
theorem left_pos (i : Bool) : 0 < leftEnd i := by cases i <;> norm_num [leftEnd]

theorem slope_eq {g f : ℝ → ℝ} {i : Bool} {t : ℝ} (ht : leftEnd i ≤ t) :
    slope g f i t = (level g f i t + level g f (!i) (t-1))/t := by
  cases i
  · change 2 ≤ t at ht
    simp [slope, not_lt_of_ge ht]
  · simp [slope]

namespace Delay
variable {g f : ℝ → ℝ} {i : Bool} {t u v : ℝ}

theorem pos (P : Delay g f) (ht : leftEnd i ≤ t) : 0 < level g f i t := by
  cases i
  · exact P.lower_pos _
  · exact P.upper_pos _ ht

theorem mono (P : Delay g f) (ht : leftEnd i ≤ t) (hu : t ≤ u) :
    level g f i u ≤ level g f i t := by
  cases i
  · exact P.lower_mono _ _ hu
  · exact P.upper_mono _ _ ht hu

theorem opp_pos (P : Delay g f) (ht : leftEnd i - 1 - 15/1000 ≤ t) :
    0 < level g f (!i) t := by
  cases i
  · change 2-1-15/1000 ≤ t at ht
    exact P.upper_pos _ (by linarith)
  · exact P.lower_pos _

theorem slope_pos (P : Delay g f) (ht : leftEnd i ≤ t) : 0 < slope g f i t := by
  rw [slope_eq ht]
  exact div_pos (add_pos (P.pos ht) (P.opp_pos (i := i) (by linarith))) ((left_pos i).trans_le ht)

theorem slope_mono (P : Delay g f) (ht : leftEnd i ≤ t) (hu : t ≤ u) :
    slope g f i u ≤ slope g f i t := by
  rw [slope_eq ht, slope_eq (ht.trans hu)]
  have h1 := P.mono ht hu
  have h2 : level g f (!i) (u-1) ≤ level g f (!i) (t-1) := by
    cases i
    · change 2 ≤ t at ht
      exact P.upper_mono _ _ (by linarith) (by linarith)
    · exact P.lower_mono _ _ (by linarith)
  have hpos := add_pos (P.pos ht) (P.opp_pos (i := i) (t := t-1) (by linarith))
  exact (div_le_div_of_nonneg_right (add_le_add h1 h2)
    ((left_pos i).trans_le (ht.trans hu)).le).trans
    (div_le_div_of_nonneg_left hpos.le ((left_pos i).trans_le ht) hu)

theorem slope_top (P : Delay g f) : slope g f false 2 = 1 := by
  norm_num [slope,level,P.slope_two]

/-- A child slope bound on the closed active part pays the entire
loss, even when the left endpoint is below the cap. -/
theorem child (P : Delay g f) {M d : ℝ}
    (ht : leftEnd i ≤ t) (hM : 0 ≤ M)
    (hdom : ∀ s, t-1-15/1000 ≤ s → s ≤ t-1 → leftEnd (!i) ≤ s →
        slope g f (!i) s ≤ M)
    (hd : 0 ≤ d) (hd' : d ≤ 15/1000) (hu : t-1-d ≤ u) :
    level g f (!i) u ≤ level g f (!i) (t-1) + d*M := by
  rcases le_total (t-1) u with hgt | hlt
  · have hmono : level g f (!i) u ≤ level g f (!i) (t-1) := by
      cases i
      · change 2 ≤ t at ht
        exact P.upper_mono _ _ (by linarith) hgt
      · exact P.lower_mono _ _ hgt
    exact hmono.trans (le_add_of_nonneg_right (mul_nonneg hd hM))
  have clamped (s : ℝ) (hs : leftEnd (!i) ≤ s) (hu' : u ≤ s) (hs' : s ≤ t-1) :
      level g f (!i) s ≤ level g f (!i) (t-1) + d*M := by
    have hs0 := P.slope_pos hs
    have hs1 := hdom s (by linarith) hs' hs
    exact (P.support _ _ _ hs hs').trans
      (add_le_add_right (mul_le_mul (by linarith) hs1 hs0.le hd) _)
  rcases le_or_gt (leftEnd (!i)) u with ha | ha
  · exact clamped u ha le_rfl hlt
  have hi : i = true := by
    cases i
    · change 19/20 > u at ha
      change 2 ≤ t at ht
      exfalso; linarith
    · rfl
  subst i
  change u < 2 at ha
  change g u ≤ g (t-1) + d*M
  rw [P.cap _ ha.le]
  rcases le_total 2 (t-1) with he | he
  · exact clamped 2 le_rfl ha.le he
  · rw [P.cap _ he]
    exact le_add_of_nonneg_right (mul_nonneg hd hM)

end Delay
end
end Erdos708.ProductClock
