module
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
Primitive of a continuous real function on the positive half-line.
An anchored function is admissible if every increment is at most the
length times each upper bound for the integrand on that subinterval.
The supremum keeps these upper bounds. Extending an admissible function
by a line of slope any lower bound gives the converse bounds.
-/
set_option warningAsError true
namespace Erdos708.RealPrimitive
open Set
noncomputable section

def Admissible (h : ℝ → ℝ) (b : ℝ) (F : ℝ → ℝ) : Prop :=
  F 0 = 0 ∧ ∀ u v c : ℝ, 0 ≤ u → u ≤ v → v ≤ b →
    (∀ z ∈ Icc u v, h z ≤ c) → F v - F u ≤ (v-u)*c

def endpoints (h : ℝ → ℝ) (b : ℝ) : Set ℝ :=
  {y | ∃ F, Admissible h b F ∧ y = F b}

def area (h : ℝ → ℝ) (b : ℝ) := sSup (endpoints h b)

variable {h : ℝ → ℝ} {a b c : ℝ}

theorem populated (hh : Continuous h) (hb : 0 ≤ b) : (endpoints h b).Nonempty := by
  obtain ⟨x,_,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb) hh.continuousOn
  refine ⟨_,fun t => t * h x,⟨zero_mul _,?_⟩,rfl⟩
  intro u v d hu hv hb' hd
  have h1 : h x ≤ h u := hm ⟨hu,hv.trans hb'⟩
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_left (h1.trans (hd u ⟨le_rfl,hv⟩)) (sub_nonneg.mpr hv)

theorem bounded (hh : Continuous h) (hb : 0 ≤ b) : BddAbove (endpoints h b) := by
  obtain ⟨x,_,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb) hh.continuousOn
  refine ⟨b*h x,?_⟩
  rintro _ ⟨F,hF,rfl⟩
  simpa [hF.1] using hF.2 0 b (h x) le_rfl hb le_rfl (fun _ hz => hm hz)

theorem area_upper (hh : Continuous h) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : ∀ z ∈ Icc a b, h z ≤ c) :
    area h b - area h a ≤ (b-a)*c := by
  rw [sub_le_iff_le_add]
  apply csSup_le (populated hh (ha.trans hab))
  rintro _ ⟨F,hF,rfl⟩
  have hs : F a ≤ area h a := by
    apply le_csSup (bounded hh ha)
    refine ⟨F,⟨hF.1,?_⟩,rfl⟩
    exact fun u v d hu hv hva hd => hF.2 u v d hu hv (hva.trans hab) hd
  linarith [hF.2 a b c ha hab le_rfl hc]

theorem extend {F : ℝ → ℝ} (hF : Admissible h a F)
    (ha : 0 ≤ a) (hc : ∀ z ∈ Icc a b, c ≤ h z) :
    Admissible h b (fun t => if t ≤ a then F t else F a + (t-a)*c) := by
  constructor
  · simpa [ha] using hF.1
  intro u v d hu hv hv' hd
  dsimp only
  by_cases h1 : v ≤ a
  · rw [ite_eq_left h1, ite_eq_left (hv.trans h1)]
    exact hF.2 _ _ _ hu hv h1 hd
  rw [ite_eq_right h1]
  by_cases h2 : u ≤ a
  · rw [ite_eq_left h2]
    have h3 : a ≤ v := le_of_not_ge h1
    have h4 := (hc a ⟨le_rfl,h3.trans hv'⟩).trans (hd a ⟨h2,h3⟩)
    have h5 := hF.2 u a d hu h2 le_rfl (fun z hz => hd z ⟨hz.1,hz.2.trans h3⟩)
    linarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h3)]
  rw [ite_eq_right h2]
  have h3 := (hc u ⟨le_of_not_ge h2,hv.trans hv'⟩).trans (hd u ⟨le_rfl,hv⟩)
  linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hv)]

theorem area_lower (hh : Continuous h) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : ∀ z ∈ Icc a b, c ≤ h z) :
    (b-a)*c ≤ area h b - area h a := by
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  apply csSup_le (populated hh ha)
  rintro _ ⟨F,hF,rfl⟩
  have hh' : (if b ≤ a then F b else F a + (b-a)*c) ≤ area h b :=
    le_csSup (bounded hh (ha.trans hab)) ⟨_,extend hF ha hc,rfl⟩
  rcases hab.eq_or_lt with h0|h0
  · subst b
    simpa using hh'
  rw [ite_eq_right (not_le.mpr h0)] at hh'
  linarith

theorem area_mean (hh : Continuous h) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ z ∈ Icc a b, area h b - area h a = (b-a)*h z := by
  rcases hab.eq_or_lt with h0|h0
  · subst b
    exact ⟨a,⟨le_rfl,le_rfl⟩,by simp⟩
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hh.continuousOn
  obtain ⟨y,hy,hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hh.continuousOn
  have hp := sub_pos.mpr h0
  have h1 : h x ≤ (area h b-area h a)/(b-a) := by
    rw [le_div_iff₀ hp, mul_comm]
    exact area_lower hh ha hab (fun _ hz => hm hz)
  have h2 : (area h b-area h a)/(b-a) ≤ h y := by
    rw [div_le_iff₀ hp, mul_comm]
    exact area_upper hh ha hab (fun _ hz => hM hz)
  obtain ⟨z,hz,he⟩ := isPreconnected_Icc.intermediate_value hx hy hh.continuousOn
    (show _ ∈ Icc (h x) (h y) from ⟨h1,h2⟩)
  exact ⟨z,hz,by rw [he, mul_div_cancel₀ _ hp.ne']⟩


theorem center (hh : Continuous h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z, |z-a| ≤ |b-a| ∧ area h b - area h a = (b-a)*h z := by
  rcases le_total a b with h0|h0
  · obtain ⟨z,⟨hz,hz'⟩,he⟩ := area_mean hh ha h0
    refine ⟨z,?_,he⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hz), abs_of_nonneg (sub_nonneg.mpr h0)]
    linarith
  obtain ⟨z,⟨hz,hz'⟩,he⟩ := area_mean hh hb h0
  refine ⟨z,?_,by linarith⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hz'), abs_of_nonpos (sub_nonpos.mpr h0)]
  linarith

theorem area_continuous (hh : Continuous h) (ha : 0 < a) : ContinuousAt (area h) a := by
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨δ,hd,hd'⟩ := Metric.continuousAt_iff.mp (hh.continuousAt (x:=a)) 1 zero_lt_one
  have hp : 0 < |h a|+1 := by positivity
  refine ⟨min a (min δ (ε/(|h a|+1))), by positivity, ?_⟩
  intro b hb
  rw [Real.dist_eq, lt_min_iff, lt_min_iff] at hb
  have hb' : 0 < b := by linarith [(abs_lt.mp hb.1).1]
  obtain ⟨z,hz,hs⟩ := center hh ha.le hb'.le
  have hz' := hd' (x:=z) (by rw [Real.dist_eq]; exact hz.trans_lt hb.2.1)
  rw [Real.dist_eq] at hz'
  have hbound : |h z| ≤ |h a|+1 := by
    have hx := abs_add_le (h z - h a) (h a)
    rw [sub_add_cancel] at hx
    linarith
  rw [Real.dist_eq, hs, abs_mul]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_lt ((lt_div_iff₀ hp).mp hb.2.2)

def integral (h : ℝ → ℝ) (x : ℝ) : ℝ := area h (max x 1)

theorem integral_continuous (hh : Continuous h) : Continuous (integral h) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (area_continuous hh (by linarith [le_max_right x (1:ℝ)] : 0 < max x 1)).comp (f:=fun t : ℝ => max t 1)
    (show ContinuousAt (fun t : ℝ => max t 1) x from (continuous_id.max continuous_const).continuousAt)

theorem integral_congr {g : ℝ → ℝ} (ha : 1 ≤ a)
    (he : ∀ t : ℝ, t ≤ a → h t = g t) : integral h a = integral g a := by
  have ha' : ∀ F, Admissible h a F ↔ Admissible g a F := by
    intro F
    constructor
    · rintro ⟨h0,hf⟩
      refine ⟨h0,fun u v c hu huv hv hc => hf u v c hu huv hv ?_⟩
      intro z hz
      rw [he z (hz.2.trans hv)]
      exact hc _ hz
    · rintro ⟨h0,hf⟩
      refine ⟨h0,fun u v c hu huv hv hc => hf u v c hu huv hv ?_⟩
      intro z hz
      rw [← he z (hz.2.trans hv)]
      exact hc _ hz
  have hs : endpoints h a = endpoints g a := by ext; simp only [endpoints, mem_ofPred_eq, ha']
  simp only [integral, max_eq_left ha, area, hs]

end
end Erdos708.RealPrimitive
