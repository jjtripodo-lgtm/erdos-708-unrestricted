module
public import Erdos708.BuchstabScaled
public import Erdos708.BuchstabSystem
public import Erdos708.BuchstabRolle

@[expose] public section


/-! The elementary primitive has the specified derivative; the constructed
pair therefore satisfies the classical delay equations. -/
set_option warningAsError true
namespace Erdos708.RealPrimitive
open Set
noncomputable section

theorem derivative {h : ℝ → ℝ} (hh : Continuous h) {t : ℝ} (ht : 0 < t) :
    Rate (area h) (h t) t := by
  rw [Rate, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x:=t)) ε hε
  refine ⟨min t δ,lt_min ht hδ,?_⟩
  intro y hy hy'
  have hne : y ≠ t := hy
  rw [Real.dist_eq, lt_min_iff] at hy'
  have hp : 0 ≤ y := by linarith [(abs_lt.mp hy'.1).1]
  obtain ⟨z,hz,he⟩ := center hh ht.le hp
  rw [he, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
  exact hδ' (by rw [Real.dist_eq]; exact hz.trans_lt hy'.2)

/-- Integral mean on a positive interval, strictly interior. -/
theorem interior_mean {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ z ∈ Ioo a b, area h b - area h a = (b-a)*h z := by
  have hcont : ContinuousOn (area h) (Icc a b) :=
    fun _ hx => (area_continuous hh (ha.trans_le hx.1)).continuousWithinAt
  obtain ⟨z,hz,he⟩ := mean_rate (area h) h hab hcont
    (fun _ hx => derivative hh (ha.trans hx.1))
  exact ⟨z,hz,by rw [he,mul_div_cancel₀ _ (sub_pos.mpr hab).ne']⟩

end
end Erdos708.RealPrimitive

namespace Erdos708.DelayBuild
open Set Filter Erdos708.RealPrimitive Erdos708.ProductClock
noncomputable section

def weight (κ : ℝ) (i : Bool) (x : ℝ) : ℝ := x * levelAt κ i x

theorem weight_cont (κ : ℝ) (i : Bool) : Continuous (weight κ i) :=
  continuous_id.mul (level_cont κ i)

theorem scaled (κ : ℝ) (i : Bool) {t : ℝ} (ht : leftEnd i ≤ t) :
    weight κ i t = 2 * start κ i 2 - (area (other κ i) t - area (other κ i) 2) := by
  cases i
  · exact scaled_after κ false ht
  · exact scaled_upper κ ht

theorem weight_deriv (κ : ℝ) (i : Bool) {t : ℝ} (ht : leftEnd i < t) :
    Rate (weight κ i) (-other κ i t) t := by
  have hd := (derivative (other_cont κ i) ((left_pos i).trans ht)).sub_const (area (other κ i) 2)
  apply (hd.const_sub (2 * start κ i 2)).congr (scaled κ i ht.le)
  filter_upwards [lt_mem_nhds ht] with x hx
  exact scaled κ i hx.le

theorem step (κ : ℝ) (i : Bool) (u v : ℝ) (hu : leftEnd i ≤ u) (hv : u ≤ v) :
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      u*levelAt κ i u - v*levelAt κ i v = (v-u)*levelAt κ (!i) z := by
  have h0 := (left_pos i).trans_le hu
  obtain ⟨z,⟨hz,hz'⟩,he⟩ := area_mean (other_cont κ i) h0.le hv
  refine ⟨z-1,by linarith,by linarith,?_⟩
  change weight κ i u - weight κ i v = (v-u)*other κ i z
  rw [scaled κ i hu, scaled κ i (hu.trans hv)]
  linarith

def joint (κ : ℝ) := mass (levelAt κ false) (levelAt κ true)

theorem joint_cont (κ : ℝ) : Continuous (joint κ) :=
  continuous_id.mul ((level_cont κ false).add (level_cont κ true))

theorem joint_deriv (κ : ℝ) {x : ℝ} (hx : 2 < x) :
    Rate (joint κ) (-(levelAt κ false (x-1)+levelAt κ true (x-1))) x := by
  have hg := weight_deriv κ false (t:=x) hx
  have hf := weight_deriv κ true (t:=x) (by change 19/20 < x; linarith)
  have hs : joint κ = fun z => weight κ false z + weight κ true z := by
    funext z
    simp [joint,mass,weight,mul_add]
  rw [hs]
  have he : -(levelAt κ false (x-1)+levelAt κ true (x-1)) =
      -other κ false x + -other κ true x := by
    simp [other, neg_add_rev]
  rw [he]
  exact hg.add hf

def phase (κ : ℝ) := centered (levelAt κ false) (levelAt κ true) κ

theorem phase_cont (κ : ℝ) : Continuous (fun x => x * phase κ x) :=
  continuous_id.mul (continuous_const.sub
    (((level_cont κ false).sub (level_cont κ true)).div_const 2))

theorem phase_deriv (κ : ℝ) {x : ℝ} (hx : 2 < x) :
    Rate (fun y => y * phase κ y) (phase κ (x-1)) x := by
  have hg := weight_deriv κ false (t:=x) hx
  have hf := weight_deriv κ true (t:=x) (by change 19/20 < x; linarith)
  have hd := (Rate.linear x κ).sub ((hg.sub hf).div_const 2)
  have he : phase κ (x-1) = κ - (-other κ false x - -other κ true x)/2 := by
    simp only [phase,centered,other,Bool.not_true,Bool.not_false]
    ring
  rw [he]
  apply hd.congr
  · simp only [phase,centered,weight]
    ring
  filter_upwards with z
  simp only [phase,centered,weight]
  ring

end
end Erdos708.DelayBuild
