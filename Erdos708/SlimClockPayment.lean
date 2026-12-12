module
public import Erdos708.SlimClockChain
public import Erdos708.SlimClockConstants

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock.Compact
open Constants
noncomputable section

/-- Local numerical consequences of the classical profiles. short uses concavity at log 2 and the extra positive increment. -/
structure Terminal (g f h : ℝ → ℝ) (κ : ℝ) : Prop where
  hcap : ∀ t, 0 ≤ h t ∧ h t ≤ 85/1000
  short : ∀ t z y : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ y → y ≤ 19/100 →
    2+(z+y) ≤ t → t ≤ 33/10 → 138/100*z+9/10*y ≤ t*(κ - g t)
  long : ∀ t : ℝ, 3 ≤ t → t*(g t + f t) ≤ 615/1000 ∧ t*h t ≤ 28/100

namespace PrimeStep
variable {a b x p w κ : ℝ} {g f h : ℝ → ℝ}

theorem shapes (r : PrimeStep a b x p) :
    0 < 1/x ∧ 1/x ≤ 100/639 ∧ 0 < x*a ∧ 1-(1/x)^2/2 ≤ x*a ∧
      x*a ≤ 1+(1/x)^2/2 ∧ x*a ≤ 1013/1000 := by
  have hx := r.logLarge
  have hx0 : 0 < x := by linarith
  have hx1 : 1/x ≤ 100/639 := (div_le_iff₀ hx0).mpr (by linarith)
  obtain ⟨ha,hab,_,_,_⟩ := r.bounds
  have hu := (mul_le_mul_of_nonneg_right hab hx0.le).trans r.upper
  have h1 : (1/x)^2/2 = 1/(2*x^2) := by field_simp
  have h2 := mul_self_le_mul_self (show 0 ≤ 1/x by positivity) hx1
  refine ⟨by positivity,hx1,by positivity,?_,?_,?_⟩
  · linarith only [h1,r.lower]
  · linarith only [h1,hu]
  · nlinarith only [h1,hu,h2]

theorem shift (r : PrimeStep a b x p) (hw : 2*x ≤ w) (hw' : w ≤ 3*x) :
    0 ≤ w/x-2+1/5*(1/x)+6*(1/x)^2 ∧
    w/x-2+1/5*(1/x)+6*(1/x)^2 ≤ 119/100 ∧
    2+(w/x-2+1/5*(1/x)+6*(1/x)^2) ≤ time (w+1/5) a ∧
    time (w+1/5) a ≤ 33/10 := by
  obtain ⟨hu,hu',ha,hα,hα',_⟩ := r.shapes
  have hx0 : 0 < x := by linarith [r.logLarge]
  have hv : 2 ≤ w/x := (le_div_iff₀ hx0).mpr hw
  have hv' : w/x ≤ 3 := (div_le_iff₀ hx0).mpr hw'
  have hu1 : 1/x ≤ 16/100 := by linarith
  obtain ⟨hy,hy'⟩ := short_log_argument hu.le hu' hv hv'
  have he : time (w+1/5) a = (x*a)*(w/x+1/5*(1/x)+8*(x*a)*(1/x)^2) := by
    unfold time
    field_simp
  rw [he]
  exact ⟨hy,hy',by linarith only [shifted_parameter hu.le hu1 hv hv' hα],
    (short_parameter_upper hu.le hu1 (by linarith) hv' ha.le hα').le⟩

theorem short_gain (r : PrimeStep a b x p) (P : Terminal g f h κ)
    (hw : 2*x ≤ w) (hw' : w ≤ 3*x) :
    1235/1000*(w/x-2)+247/100*(1/x)^2 <
      w*(a*κ - charge g h (w+1/5) a) := by
  obtain ⟨hy,hy',ht,ht'⟩ := r.shift hw hw'
  obtain ⟨hu,_,hα,_,_,hα'⟩ := r.shapes
  have hx0 : 0 < x := by linarith [r.logLarge]
  have hv : 2 ≤ w/x := (le_div_iff₀ hx0).mpr hw
  have hpay := short_payment hu hv
  obtain ⟨ha,hab,hb,_,_⟩ := r.bounds
  let t := time (w+1/5) a
  have hv' : w/x ≤ 3 := (div_le_iff₀ hx0).mpr hw'
  have hq : 1/5*(1/x)+6*(1/x)^2 ≤ 19/100 := by
    have hu1 := r.shapes.2.1
    nlinarith only [hu1,mul_self_le_mul_self hu.le hu1]
  have hlow := P.short _ (w/x-2) (1/5*(1/x)+6*(1/x)^2) (by linarith)
    (by linarith) (by positivity) hq (by linarith only [ht]) ht'
  obtain ⟨hh,hh'⟩ := P.hcap t
  have hcost := short_h_cost ht' hh hh' hα.le hα'
  have hcancel : t * h t * (x*a)^2 * (1/x)^2 = t*h t * a^2 := by field_simp
  have hsmall : t*h t*a^2 ≤ 3/10*(1/x)^2 := by
    rw [← hcancel]
    exact mul_le_mul_of_nonneg_right hcost.le (sq_nonneg _)
  let v := a*κ - charge g h (w+1/5) a
  have hv1 : (w+(1/5+8*a))*v = t*(κ-g t) - t*h t*a^2 := by
    unfold v charge t time
    ring
  have hzz : 1235/1000*(w/x-2)+247/100*(1/x)^2 <
      895/1000 * ((w+(1/5+8*a))*v) := by
    change _ ≤ t*(κ-g t) at hlow
    linarith only [hpay,hlow,hsmall,hv1]
  have hvpos : 0 ≤ v := by
    have ht0 : 0 ≤ 1235/1000*(w/x-2)+247/100*(1/x)^2 := by
      linarith only [hv,sq_nonneg (1/x)]
    have ht1 : 0 < (w+(1/5+8*a))*v := by linarith only [ht0,hzz]
    exact (pos_of_mul_pos_right ht1 (by linarith)).le
  have hr := short_width_ratio (show 1278/100 ≤ w by linarith [r.logLarge])
    (show 1/5+8*a ≤ 148/100 by linarith)
  exact hzz.trans_le (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr.le hvpos)

theorem long_time (r : PrimeStep a b x p) (hw : 3*x ≤ w) :
    3 ≤ time (w+1/5) a := by
  have hx := r.logLarge
  have he : 3*x/x = 3 := by field_simp
  have ha := r.bounds.1
  have h1 := (r.shift (show 2*x ≤ 3*x by linarith) le_rfl).2.2.1
  have hu := r.shapes.1
  rw [he] at h1
  unfold time at *
  linarith only [h1,hu,sq_nonneg (1/x),mul_le_mul_of_nonneg_left hw ha.le]

theorem long_gap (r : PrimeStep a b x p) (P : Terminal g f h κ)
    (hw : 3*x ≤ w) :
    w*(charge g h (w+1/5) a + charge f h (w+1/5) a) ≤ 63/100 := by
  obtain ⟨ha,hab,hb,_,_⟩ := r.bounds
  let t := time (w+1/5) a
  let v := charge g h (w+1/5) a + charge f h (w+1/5) a
  have ht := r.long_time hw
  obtain ⟨hgf,hh⟩ := P.long _ ht
  have hsq := mul_self_le_mul_self ha.le (hab.trans hb)
  have h1 : (w+(1/5+8*a))*v = t*(g t+f t)+2*(t*h t)*a^2 := by
    unfold v charge t time
    ring
  have h2 : (w+(1/5+8*a))*v ≤ 63/100 := by
    change t*(g t+f t) ≤ 615/1000 at hgf
    change t*h t ≤ 28/100 at hh
    linarith only [hgf,mul_le_mul_of_nonneg_right hh (sq_nonneg a),hsq,h1]
  change w*v ≤ _
  have hw0 : 0 < w := by linarith [r.logLarge]
  rcases le_or_gt v 0 with hv | hv
  · linarith only [mul_nonpos_of_nonneg_of_nonpos hw0.le hv]
  · linarith only [mul_pos (show 0 < 1/5+8*a by positivity) hv,h2]

end PrimeStep
end
end Erdos708.ProductClock.Compact
