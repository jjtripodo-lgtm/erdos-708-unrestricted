module
public import Erdos708.BuchstabDeriv

@[expose] public section

set_option warningAsError true
namespace Erdos708.DelayBuild
open Set Filter Erdos708.RealPrimitive Erdos708.ProductClock
noncomputable section

theorem joint_first (κ : ℝ) {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) :
    joint κ x = 2 := by
  have hu := upper κ (by linarith : 19/20 ≤ x) (by linarith)
  change x * (levelAt κ false x + levelAt κ true x) = 2
  rw [lower κ hx', add_comm, hu, mul_div_cancel₀ _ (by linarith : x ≠ 0)]

def balance (κ : ℝ) (x : ℝ) : ℝ :=
  (x-1)*joint κ x - (area (joint κ) x - area (joint κ) (x-1))

theorem balance_start (κ : ℝ) : balance κ 2 = 0 := by
  obtain ⟨z,hz,hz'⟩ := area_mean (joint_cont κ) (a:=1) (b:=2) (by norm_num) (by norm_num)
  rw [joint_first κ hz.1 hz.2] at hz'
  rw [balance, joint_first κ (by norm_num : (1:ℝ) ≤ 2) le_rfl, show (2:ℝ)-1=1 by norm_num]
  linarith

theorem balance_cont (κ : ℝ) {x : ℝ} (hx : 2 ≤ x) : ContinuousAt (balance κ) x := by
  have hj := joint_cont κ
  have h1 : ContinuousAt (area (joint κ)) x := area_continuous hj (by linarith)
  have h2 : ContinuousAt (fun t => area (joint κ) (t-1)) x :=
    (area_continuous hj (a:=x-1) (by linarith)).comp (f:=fun t : ℝ => t-1)
      (continuousAt_id.sub continuousAt_const)
  exact ((continuousAt_id.sub continuousAt_const).mul hj.continuousAt).sub (h1.sub h2)

theorem balance_deriv (κ : ℝ) {x : ℝ} (hx : 2 < x) :
    Rate (balance κ) 0 x := by
  have hj := joint_cont κ
  have h1 := derivative hj (by linarith : 0 < x)
  have h2 := (derivative hj (by linarith : 0 < x-1)).shift_one (x:=x)
  have hd := ((joint_deriv κ hx).mul_shift 1).sub (h1.sub h2)
  have he : joint κ x + (x-1)*(-(levelAt κ false (x-1)+levelAt κ true (x-1))) -
      (joint κ x-joint κ (x-1)) = 0 := by
    unfold joint mass
    ring
  rw [← he]
  exact hd

/-- The rolling average relation follows from zero derivative of the
difference and its value at 2. There is no asymptotic argument here. -/
theorem rolling (κ : ℝ) (t : ℝ) (ht : 2 ≤ t) :
    ∃ z, t-1 < z ∧ z < t ∧ (t-1)*joint κ t = joint κ z := by
  have hb : balance κ t = 0 := by
    rcases ht.eq_or_lt with he|he
    · exact he ▸ balance_start κ
    have hcont : ContinuousOn (balance κ) (Icc 2 t) :=
      fun _ hx => (balance_cont κ hx.1).continuousWithinAt
    obtain ⟨z,_,hh⟩ := mean_rate (balance κ) (fun _ => 0) he hcont
      (fun _ hx => balance_deriv κ hx.1)
    rw [eq_div_iff (sub_pos.mpr he).ne', balance_start] at hh
    linarith
  obtain ⟨z,hz,he⟩ := interior_mean (joint_cont κ) (by linarith : 0 < t-1) (by linarith : t-1 < t)
  rw [balance] at hb
  exact ⟨z,hz.1,hz.2,by linarith⟩

theorem joint_step (κ : ℝ) (u v : ℝ) (hu : 2 ≤ u) (hv : u ≤ v) :
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      joint κ u - joint κ v = (v-u)*(levelAt κ false z + levelAt κ true z) := by
  rcases hv.eq_or_lt with h|h
  · subst v
    exact ⟨u-1,le_rfl,le_rfl,by simp⟩
  obtain ⟨z,hz,he⟩ := mean_rate (joint κ)
    (fun x => -(levelAt κ false (x-1)+levelAt κ true (x-1))) h
    (joint_cont κ).continuousOn (fun _ hx => joint_deriv κ (hu.trans_lt hx.1))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  exact ⟨z-1,by linarith [hz.1],by linarith [hz.2],by linarith⟩

theorem phase_step (κ : ℝ) (u v : ℝ) (hu : 2 ≤ u) (hv : u ≤ v) :
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      v*phase κ v - u*phase κ u = (v-u)*phase κ z := by
  rcases hv.eq_or_lt with h|h
  · subst v
    exact ⟨u-1,le_rfl,le_rfl,by simp⟩
  obtain ⟨z,hz,he⟩ := mean_rate (fun x => x*phase κ x)
    (fun x => phase κ (x-1)) h (phase_cont κ).continuousOn
    (fun _ hx => phase_deriv κ (hu.trans_lt hx.1))
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  exact ⟨z-1,by linarith [hz.1],by linarith [hz.2],by linarith⟩

theorem equations (κ : ℝ) : Equations (levelAt κ false) (levelAt κ true) κ where
  lower _ ht := lower κ ht
  upper _ ht ht' := upper κ ht ht'
  step i u v hu hv := by
    cases i
    · exact step κ false u v hu hv
    · exact step κ true u v hu hv
  total := joint_step κ
  average := rolling κ
  difference := phase_step κ

theorem exists_equations (κ : ℝ) : ∃ g f, Equations g f κ := ⟨_,_,equations κ⟩

end
end Erdos708.DelayBuild
