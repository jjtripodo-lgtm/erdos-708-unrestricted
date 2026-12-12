module
public import Erdos708.BuchstabSystem

@[expose] public section


/-! Classical delay estimates from finite mean-value secants. -/
set_option warningAsError true
namespace Erdos708.ProductClock
open Erdos708.Buchstab
noncomputable section
namespace Equations
variable {g f : ℝ → ℝ} {κ : ℝ} (P : Equations g f κ) (hc : EulerValue κ)
include P hc

theorem low_pos (t : ℝ) : 0 < g t := by
  by_cases h : t ≤ 2
  · rw [P.lower _ h]
    linarith [(P.constant_bounds hc).1]
  · exact P.positive hc false _ (by linarith)

theorem active_pos {i : Bool} {t : ℝ} (ht : leftEnd i ≤ t) :
    0 < level g f i t := by
  apply P.positive hc
  cases i
  · change 2 ≤ t at ht
    linarith
  · exact ht

theorem opposite_pos {i : Bool} {t z : ℝ} (ht : leftEnd i ≤ t) (hz : t-1 ≤ z) :
    0 < level g f (!i) z := by
  cases i
  · change 2 ≤ t at ht
    exact P.positive hc true _ (by linarith)
  · exact P.low_pos hc _

theorem active_mono {i : Bool} {u v : ℝ} (hu : leftEnd i ≤ u) (hv : u ≤ v) :
    level g f i v ≤ level g f i u := by
  obtain ⟨z,hz,_,he⟩ := P.step i u v hu hv
  apply le_of_mul_le_mul_left _ ((left_pos i).trans_le hu)
  have hp := P.opposite_pos hc hu hz
  have hq := P.active_pos hc (hu.trans hv)
  linarith [mul_nonneg (sub_nonneg.mpr hv) hp.le, mul_le_mul_of_nonneg_right hv hq.le]

theorem low_mono (u v : ℝ) (hv : u ≤ v) : g v ≤ g u := by
  rcases le_total 2 u with hu|hu
  · exact P.active_mono hc (i:=false) hu hv
  rcases le_total 2 v with hh|hh
  · rw [P.lower u hu, ← P.lower 2 le_rfl]
    exact P.active_mono hc (i:=false) le_rfl hh
  · exact le_of_eq ((P.lower v hh).trans (P.lower u hu).symm)

theorem slope_positive {i : Bool} {t : ℝ} (ht : leftEnd i ≤ t) :
    0 < slope g f i t := by
  rw [slope_eq ht]
  exact div_pos (add_pos (P.active_pos hc ht) (P.opposite_pos hc ht le_rfl))
    ((left_pos i).trans_le ht)

theorem support_line (i : Bool) (u v : ℝ) (hu : leftEnd i ≤ u) (hv : u ≤ v) :
    level g f i u ≤ level g f i v + (v-u)*slope g f i u := by
  obtain ⟨z,hz,_,he⟩ := P.step i u v hu hv
  have hop : level g f (!i) z ≤ level g f (!i) (u-1) := by
    cases i
    · change 2 ≤ u at hu
      exact P.active_mono hc (i:=true) (by change 19/20 ≤ u-1; linarith) hz
    · exact P.low_mono hc _ _ hz
  have hp := (left_pos i).trans_le hu
  have hs : u*slope g f i u = level g f i u + level g f (!i) (u-1) := by
    rw [slope_eq hu, mul_div_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_left_comm u (v-u), hs]
  linarith [mul_le_mul_of_nonneg_left hop (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left (P.active_mono hc hu hv) (sub_nonneg.mpr hv)]

theorem opposite_support (i : Bool) (t : ℝ) (ht : leftEnd i ≤ t) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : ℝ, t-1 ≤ z →
      level g f (!i) (t-1) ≤ level g f (!i) z + (z-(t-1))*L := by
  rcases le_total (leftEnd (!i)) (t-1) with h|h
  · exact ⟨_, P.slope_positive hc h, fun z hz => P.support_line hc _ _ z h hz⟩
  cases i
  · change 2 ≤ t at ht
    change t-1 ≤ 19/20 at h
    linarith
  · change t-1 ≤ 2 at h
    have hp := P.slope_positive hc (i:=false) (t:=2) le_rfl
    refine ⟨_,hp,fun z hz => ?_⟩
    change g (t-1) ≤ g z + (z-(t-1))*slope g f false 2
    rw [P.lower _ h]
    rcases le_total 2 z with he|he
    · have hs : g 2 ≤ g z+(z-2)*slope g f false 2 :=
        P.support_line hc false 2 z le_rfl he
      rw [P.lower _ le_rfl] at hs
      linarith [mul_le_mul_of_nonneg_right h hp.le]
    · rw [P.lower _ he]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hz) hp.le)

theorem right_falls (i : Bool) (t : ℝ) (ht : leftEnd i ≤ t) :
    falls (level g f i) t (slope g f i t) := by
  obtain ⟨L,hL,hs⟩ := P.opposite_support hc i t ht
  have hp := (left_pos i).trans_le ht
  have hm := P.slope_positive hc ht
  have he : t*slope g f i t = level g f i t + level g f (!i) (t-1) := by
    rw [slope_eq ht, mul_div_cancel₀ _ hp.ne']
  intro ε hε
  refine ⟨t*ε/(slope g f i t + L),by positivity,?_⟩
  intro u hue
  obtain ⟨hu,heps⟩ := hue
  have hd := (lt_div_iff₀ (add_pos hm hL)).mp (sub_lt_iff_lt_add'.mpr heps)
  obtain ⟨z,hz,hz',hsec⟩ := P.step i t u ht hu.le
  have ha : u*(slope g f i t - ε) ≤ level g f i t + level g f (!i) z := by
    linarith [hs z hz, mul_le_mul_of_nonneg_right hz' hL.le,
      mul_le_mul_of_nonneg_right hu.le hε.le]
  apply le_of_mul_le_mul_left _ (hp.trans hu)
  linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu.le)]

theorem delay : Delay g f where
  lower_pos := P.low_pos hc
  upper_pos t ht := P.positive hc true t ht
  lower_mono := P.low_mono hc
  upper_mono _ _ ht hu := P.active_mono hc (i:=true) ht hu
  cap t ht := (P.lower t ht).trans (P.lower 2 le_rfl).symm
  first t ht hu := by rw [P.lower _ (by linarith), P.upper t ht hu]
  slope_two := by
    have h := P.upper 1 (by norm_num) (by norm_num)
    rw [P.lower 2 le_rfl]
    linarith
  right := P.right_falls hc
  support := P.support_line hc
  tail _ ht := P.tail ht

end Equations
end
end Erdos708.ProductClock
