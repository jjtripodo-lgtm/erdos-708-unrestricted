module
public import Erdos708.RampFullTrace
public import Erdos708.RampProduct

@[expose] public section

set_option warningAsError true
namespace Erdos708.ElementaryRamp
open List
noncomputable section

structure LogEnclosure (L : ℝ → ℝ) : Prop where
  nonneg : ∀ p : ℕ, 1 ≤ p → 0 ≤ L p
  lower : ∀ p : ℕ, 1 ≤ p → p ≤ limit → (logLo p:ℝ) ≤ scale * L p
  upper : ∀ p : ℕ, 1 ≤ p → p ≤ limit → (scale:ℝ)*L p ≤ logHi p

private theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale,Erdos708.Slim.S]

private theorem pos_product {ps : List ℕ} (H : ∀ p ∈ ps, 2 ≤ p) :
    0 < realV ps := by
  induction ps with
  | nil => simp [realV]
  | cons p ps ih =>
    have hp := H p (by simp)
    have hf : 0 < vFactor p := by
      apply div_pos
      · exact_mod_cast (by omega : 0 < p-1)
      · exact_mod_cast (by omega : 0 < p)
    exact mul_pos hf (ih (fun a ha ↦ H a (by simp [ha])))

private theorem nonneg_sum (ps : List ℕ) : 0 ≤ realK ps := by
  induction ps with
  | nil => simp [realK]
  | cons p ps ih =>
    have hf : 0 ≤ kFactor p := by unfold kFactor; split_ifs <;> positivity
    exact add_nonneg hf ih

/-- Every prime step in the elementary ramp satisfies the two clock
inequalities. The proof consumes the entire kernel-checked arithmetic
trace; no individual prime estimates are passed as hypotheses. -/
theorem finite_clock_bounds {L : ℝ → ℝ} (HL : LogEnclosure L) {κ : ℝ}
    (hklo : (5614589688958881:ℝ) ≤ scale*κ)
    (hkhi : scale*κ ≤ (5614595303608086:ℝ))
    {a b : List ℕ} {p : ℕ} (hAll : allPrimes = a ++ p::b)
    (hp6 : 600 < p) :
    L p ≤ κ / realV a ∧ κ / (realV a * vFactor p) ≤ L p + 6/100 := by
  have hp : p ∈ allPrimes := by rw [hAll]; simp
  have hpl := (exact_labels _).mp hp
  have ha : ∀ p ∈ a, 2 ≤ p := by
    intro q hq
    have hq' : q ∈ allPrimes := by rw [hAll]; simp [hq]
    exact ((exact_labels _).mp hq').1.two_le
  have hp2 : 2 ≤ p := hpl.1.two_le
  have h1 : 1 ≤ p := by omega
  let s := (numericalPage initial a).1
  let t := (rawStep s p).1
  have Hs : VKBound s (realV a) (realK a) := initial_sound a ha
  have Ht : VKBound t (realV a*vFactor p) (realK a+kFactor p) := Hs.step hp2
  have Hok : (rawStep s p).2 = true := by
    apply numerical_step_ok
    rw [← hAll,tape_state]
  unfold rawStep at Hok
  simp only [decide_eq_true_eq] at Hok
  obtain ⟨Hl,Hr⟩ := Hok hp6
  have Hr' : (5614595303608086:ℝ)*scale ≤
      ((logLo p:ℝ)+(6:ℝ)*scale/100)*(t.vlo:ℝ) := by
    have hg : (6*scale/100:ℕ)*100 = 6*scale := by decide
    have he : ((6*scale/100:ℕ):ℝ) = (6:ℝ)*scale/100 := by
      have he' : ((6*scale/100:ℕ):ℝ)*100 = (6:ℝ)*scale := by exact_mod_cast hg
      linarith only [he']
    rw [← he, (raw_fields s p).1]
    exact_mod_cast Hr
  have Hl' : (logHi p:ℝ)*(s.vhi:ℝ) ≤ (5614589688958881:ℝ)*scale := by exact_mod_cast Hl
  have v0 := pos_product ha
  have v1 : 0 < realV a * vFactor p :=
    mul_pos v0 (div_pos (by exact_mod_cast (by omega : 0 < p-1))
      (by exact_mod_cast (by omega : 0 < p)))
  have hx0 := HL.nonneg p h1
  have hH : L p ≤ (logHi p:ℝ)/scale :=
    (le_div_iff₀ scale_pos).mpr (by simpa [mul_comm] using HL.upper p h1 hpl.2)
  have hL : (logLo p:ℝ)/scale ≤ L p :=
    (div_le_iff₀ scale_pos).mpr (by simpa [mul_comm] using HL.lower p h1 hpl.2)
  constructor
  · apply (le_div_iff₀ v0).mpr
    have h := mul_le_mul hH Hs.2.1 v0.le
      (div_nonneg (Nat.cast_nonneg _) scale_pos.le)
    have he : (logHi p:ℝ)/scale*((s.vhi:ℝ)/scale) =
        ((logHi p:ℝ)*(s.vhi:ℝ))/(scale:ℝ)^2 := by ring
    rw [he] at h
    refine h.trans ((div_le_div_of_nonneg_right Hl' (sq_nonneg _)).trans ?_)
    have hl : (5614589688958881:ℝ)/scale ≤ κ :=
      (div_le_iff₀ scale_pos).mpr (by simpa [mul_comm] using hklo)
    have he' : 5614589688958881 * (scale:ℝ)/(scale:ℝ)^2 = 5614589688958881/(scale:ℝ) := by
      field_simp [scale_pos.ne']
    rw [he']
    exact hl
  · apply (div_le_iff₀ v1).mpr
    have hTop : κ ≤ (5614595303608086:ℝ)/scale :=
      (le_div_iff₀ scale_pos).mpr (by simpa [mul_comm] using hkhi)
    have H' := div_le_div_of_nonneg_right Hr' (sq_nonneg (scale:ℝ))
    have e₁ : ((5614595303608086:ℝ)*scale)/(scale:ℝ)^2 = (5614595303608086:ℝ)/scale := by
      field_simp [scale_pos.ne']
    have e₂ : (((logLo p:ℝ)+(6:ℝ)*scale/100)*t.vlo)/(scale:ℝ)^2 =
        ((logLo p:ℝ)/scale+6/100)*((t.vlo:ℝ)/scale) := by
      field_simp [scale_pos.ne']
    rw [e₁,e₂] at H'
    exact (hTop.trans H').trans (mul_le_mul (by linarith only [hL]) Ht.1
      (div_nonneg (Nat.cast_nonneg _) scale_pos.le) (by linarith))

theorem K_anchor : (41/1000:ℝ) ≤ realK allPrimes ∧ realK allPrimes ≤ (43/1000:ℝ) := by
  have H := initial_sound allPrimes (fun p hp ↦ ((exact_labels p).mp hp).1.two_le)
  rw [tape_state] at H
  have h1 : (41/1000:ℝ) ≤ (finish.klo:ℝ)/scale := by norm_num [finish,scale,Erdos708.Slim.S]
  have h2 : (finish.khi:ℝ)/scale ≤ (43/1000:ℝ) := by norm_num [finish,scale,Erdos708.Slim.S]
  exact ⟨h1.trans H.2.2.1,H.2.2.2.trans h2⟩

end
end Erdos708.ElementaryRamp
