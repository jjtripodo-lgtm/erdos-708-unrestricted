module
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! A short real mean-value lemma using only punctured secants and the
topological Rolle theorem. This avoids any integration or operator library. -/
set_option warningAsError true
namespace Erdos708.RealPrimitive
open Set Filter
open scoped Topology
noncomputable section

def Rate (f : ℝ → ℝ) (d x : ℝ) : Prop :=
  Tendsto (fun y => (f y-f x)/(y-x)) (𝓝[≠] x) (𝓝 d)

namespace Rate
variable {f g : ℝ → ℝ} {d e x : ℝ}

theorem add (hf : Rate f d x) (hg : Rate g e x) : Rate (fun y => f y+g y) (d+e) x := by
  unfold Rate at *
  apply (hf.add hg).congr'
  filter_upwards with y
  rw [← add_div]
  ring

theorem sub (hf : Rate f d x) (hg : Rate g e x) : Rate (fun y => f y-g y) (d-e) x := by
  unfold Rate at *
  apply (hf.sub hg).congr'
  filter_upwards with y
  rw [← sub_div]
  ring

theorem const_sub (c : ℝ) (hf : Rate f d x) : Rate (fun y => c-f y) (-d) x := by
  unfold Rate at *
  apply hf.neg.congr'
  filter_upwards with y
  rw [← neg_div]
  ring

theorem sub_const (hf : Rate f d x) (c : ℝ) : Rate (fun y => f y-c) d x := by
  unfold Rate at *
  apply hf.congr'
  filter_upwards with y
  rw [sub_sub_sub_cancel_right]

theorem div_const (hf : Rate f d x) (c : ℝ) : Rate (fun y => f y/c) (d/c) x := by
  unfold Rate at *
  apply (hf.div_const c).congr'
  filter_upwards with y
  rw [← sub_div,div_right_comm]

theorem linear (x c : ℝ) : Rate (fun y => y*c) c x := by
  unfold Rate
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h : y ≠ x := hy
  rw [← sub_mul,mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)]

theorem mul_shift (hf : Rate f d x) (c : ℝ) :
    Rate (fun y => (y-c)*f y) (f x+(x-c)*d) x := by
  have ht : Tendsto (fun y => y-c) (𝓝[≠] x) (𝓝 (x-c)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  unfold Rate at *
  apply (tendsto_const_nhds.add (ht.mul hf)).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h : y-x ≠ 0 := sub_ne_zero.mpr (show y ≠ x from hy)
  field_simp
  ring

theorem shift_one (hf : Rate f d (x-1)) : Rate (fun y => f (y-1)) d x := by
  rw [Rate,Metric.tendsto_nhdsWithin_nhds] at hf ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hf ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy hy'
  have hne : y ≠ x := hy
  have hz := h (x:=y-1) (show y-1 ≠ x-1 by intro hxy; exact hne (by linarith))
    (by simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using hy')
  rwa [sub_sub_sub_cancel_right] at hz

theorem congr (hf : Rate f d x) (h : g x = f x) (he : ∀ᶠ y in 𝓝 x, g y = f y) :
    Rate g d x := by
  unfold Rate at *
  apply hf.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
  rw [h,hy]

theorem zero (hf : Rate f d x) (h : IsLocalExtr f x) : d = 0 := by
  unfold Rate at hf
  have hl := hf.mono_left (nhdsLT_le_nhdsNE x)
  have hr := hf.mono_left (nhdsGT_le_nhdsNE x)
  rcases h with h|h
  · have h0 : ∀ᶠ y in 𝓝 x, f x ≤ f y := h
    apply le_antisymm
    · apply le_of_tendsto hl
      filter_upwards [self_mem_nhdsWithin, h0.filter_mono nhdsWithin_le_nhds] with y hy h1
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr (le_of_lt hy))
    · apply ge_of_tendsto hr
      filter_upwards [self_mem_nhdsWithin, h0.filter_mono nhdsWithin_le_nhds] with y hy h1
      exact div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (le_of_lt hy))
  · have h0 : ∀ᶠ y in 𝓝 x, f y ≤ f x := h
    apply le_antisymm
    · apply le_of_tendsto hr
      filter_upwards [self_mem_nhdsWithin, h0.filter_mono nhdsWithin_le_nhds] with y hy h1
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sub_nonneg.mpr (le_of_lt hy))
    · apply ge_of_tendsto hl
      filter_upwards [self_mem_nhdsWithin, h0.filter_mono nhdsWithin_le_nhds] with y hy h1
      exact div_nonneg_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr (le_of_lt hy))
end Rate

theorem mean_rate (f d : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, Rate f (d x) x) :
    ∃ z ∈ Ioo a b, d z = (f b - f a)/(b-a) := by
  let c := (f b - f a)/(b-a)
  let F := fun x => f x - x*c
  have hF : ContinuousOn F (Icc a b) :=
    hc.sub (continuousOn_id.mul continuousOn_const)
  have he : F a = F b := by
    have h : c*(b-a) = f b - f a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
    unfold F
    linarith
  obtain ⟨z,hz,h0⟩ := exists_isLocalExtr_Ioo hab hF he
  exact ⟨z,hz,sub_eq_zero.mp (((hd z hz).sub (Rate.linear z c)).zero h0)⟩

end
end Erdos708.RealPrimitive
