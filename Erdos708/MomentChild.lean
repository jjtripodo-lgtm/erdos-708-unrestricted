module
public import Erdos708.ClockLocal

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment

structure ClockArgs (a b p x z : ℝ) : Prop where
  large : 600 < p
  clock : a = b-b/p
  hz : z ∈ Set.Icc a b
  pos : 0 < z
  bound : z ≤ 5/32
  range : |1/z-x| ≤ 16/100
  band : (0 ≤ 1/z-x ∧ 1/z-x ≤ 6/100) ∨ (250000 < p ∧ z < 1/12)

structure ChildBounds (t u x z b : ℝ) : Prop where
  lower : t-1-25/1000 ≤ u
  upper : t ≤ 9 → u ≤ t-1+25/1000
  drift : |(1/z-x)*z| ≤ 25/1000
  forward : x*z ≤ t → t-1+(1/z-x)*z ≤ u
  flat : t < x*z → u < 2 ∧ t-1+(1/z-x)*z < 2
  ratio : b^2 ≤ 1004/1000*z^2
  extra : 6*z^2 ≤ 16/100

variable {a b p x z : ℝ}

private theorem ClockArgs.tiny (C : ClockArgs a b p x z) :
    |(1/z-x)*z| ≤ 14/1000 ∧ (600/599:ℝ)*z ≥ b ∧
    (|(1/z-x)*z| ≤ 1/100 ∨ (250000/249999:ℝ)*z ≥ b) := by
  have h := C.hz.1
  have hp := C.large
  have hp0 : 0 < p := by linarith
  have hi := C.hz.2
  have hz := C.pos
  rw [C.clock] at h
  have hr := (le_div_iff₀ hp0).mp (show b-z ≤ b/p by linarith)
  have hb : 600/599*z ≥ b := by nlinarith
  rw [abs_mul,abs_of_pos hz]
  rcases C.band with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · rw [abs_of_nonneg hl]
    have hm := mul_le_mul hu C.bound hz.le (by norm_num)
    exact ⟨by linarith only [hm],hb,Or.inl (by linarith only [hm])⟩
  · have hm := mul_le_mul C.range hu.le hz.le (by norm_num)
    exact ⟨by linarith only [hm],hb,Or.inr (by nlinarith)⟩

theorem ClockArgs.compare (C : ClockArgs a b p x z) (w : ℝ)
    (hw : 19/20 ≤ z*(w+6*z)) :
    ChildBounds (z*(w+6*z)) (b*(w-x+6*b)) x z b := by
  let t := z*(w+6*z)
  let u := b*(w-x+6*b)
  let δ := (b-z)/z
  have hz := C.pos
  have hb := hz.trans_le C.hz.2
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr C.hz.2) hz.le
  obtain ⟨hr,hb',hband⟩ := C.tiny
  have hδ' : δ ≤ 1/599 := (div_le_iff₀ hz).mpr (by linarith only [hb'])
  have hb0 : b ≤ 16/100 := by linarith only [hb',C.bound]
  have he : 6*b*z ≤ 16/100 := by
    have hm := mul_le_mul hb0 C.bound hz.le (by norm_num)
    linarith only [hm]
  have h0 : 0 ≤ 6*b*z := by positivity
  have h1 : t-1+(1/z-x)*z = t-x*z := by field_simp; ring
  have h2 : u = t-x*z+δ*(t-x*z+6*b*z) := by
    unfold u t δ
    field_simp
    ring
  have h3 := abs_le.mp hr
  have h4 : 93/100 ≤ x*z ∧ x*z ≤ 102/100 := by
    constructor <;> linarith only [h1,h3.1,h3.2]
  change 19/20 ≤ t at hw
  have hl : t-1-25/1000 ≤ u := by
    have hm := mul_le_mul_of_nonneg_left
      (show -1 ≤ t-x*z+6*b*z by linarith only [hw,h4.2,h0]) hδ
    linarith only [h1,h2,h3.1,hm,hδ']
  have hu (ht : t ≤ 9) : u ≤ t-1+25/1000 := by
    have hm := mul_le_mul_of_nonneg_left
      (show t-x*z+6*b*z ≤ 33/4 by linarith only [ht,h4.1,he]) hδ
    rcases hband with h|h
    · linarith only [h1,h2,(abs_le.mp h).2,hm,hδ']
    · have hδ'' : δ ≤ 1/249999 := (div_le_iff₀ hz).mpr (by linarith only [h])
      linarith only [h1,h2,h3.2,hm,hδ'']
  refine ⟨hl,hu,by linarith only [hr],?_,?_,?_,?_⟩
  · intro h
    change x*z ≤ t at h
    change t-1+(1/z-x)*z ≤ u
    rw [h1,h2]
    exact le_add_of_nonneg_right (mul_nonneg hδ (add_nonneg (sub_nonneg.mpr h) h0))
  · intro h
    change t < x*z at h
    change u < 2 ∧ t-1+(1/z-x)*z < 2
    have hh := hu (by linarith only [h,h4.2])
    constructor <;> linarith only [h,h4.2,hh,h1]
  · have hm := mul_self_le_mul_self hb.le hb'
    nlinarith only [hm,sq_nonneg z]
  · have hm := mul_self_le_mul_self hz.le C.bound
    nlinarith only [hm]

end Erdos708.ProductClock.Moment
