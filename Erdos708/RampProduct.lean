module
public import Erdos708.RampEnumeration
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


set_option warningAsError true
namespace Erdos708.ElementaryRamp
open List
noncomputable section

private theorem Spos : 0 < (scale:ℝ) := by
  norm_num [scale,Erdos708.Slim.S]

theorem floor_le (a b : ℕ) (hb : 0 < b) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem ceil_ge (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ ceilD a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ)<b)).mpr
  have hmod := Nat.mod_lt (a+b-1) hb
  have h := Nat.mod_add_div (a+b-1) b
  rw [Nat.mul_comm] at h
  change (a:ℝ) ≤ (ceilD a b:ℝ)*b
  exact_mod_cast (by unfold ceilD; omega :
    a ≤ ceilD a b*b)

def vFactor (p : ℕ) : ℝ := ((p-1:ℕ):ℝ)/p
def kFactor (p : ℕ) : ℝ := if 600 < p then (64/1000)/(p:ℝ) else 0

def realV (ps : List ℕ) : ℝ := (ps.map vFactor).prod
def realK (ps : List ℕ) : ℝ := (ps.map kFactor).sum

def VKBound (s : RawState) (v k : ℝ) : Prop :=
  (s.vlo:ℝ)/scale ≤ v ∧ v ≤ (s.vhi:ℝ)/scale ∧
  (s.klo:ℝ)/scale ≤ k ∧ k ≤ (s.khi:ℝ)/scale

private theorem power_keeps (p l h fuel e q : ℕ) (s : RawState) :
    let t := addPowers p l h fuel e q s
    t.vlo=s.vlo ∧ t.vhi=s.vhi ∧ t.klo=s.klo ∧ t.khi=s.khi := by
  induction fuel generalizing e q s with
  | zero => simp [addPowers]
  | succ z ih =>
    by_cases hq : limit < q
    · simp [addPowers, hq]
    · simpa [addPowers, hq] using
        ih (e+1) (q*p) ⟨s.vlo, s.vhi, s.klo, s.khi, s.rlo+l/q, s.rhi+ceilD h q,
          s.dlo+l*(logLo limit-e*h)/(q*scale),
          s.dhi+ceilD (h*(logHi limit-e*l)) (q*scale)⟩

theorem raw_fields (s : RawState) (p : ℕ) :
    let t := (rawStep s p).1
    t.vlo=s.vlo*(p-1)/p ∧ t.vhi=ceilD (s.vhi*(p-1)) p ∧
    t.klo=s.klo+(if 600<p then 64*scale/(1000*p) else 0) ∧
    t.khi=s.khi+(if 600<p then ceilD (64*scale) (1000*p) else 0) := by
  simp only [rawStep]
  apply power_keeps

/-- Sound interpretation of one arithmetic product-clock and moment
update, before any logarithm or κ facts enter. -/
theorem VKBound.step {s : RawState} {v k : ℝ} (H : VKBound s v k)
    {p : ℕ} (hp : 2 ≤ p) :
    VKBound (rawStep s p).1 (v*vFactor p) (k+kFactor p) := by
  have hp0 : 0 < p := by omega
  have hp1 : 0 < (p:ℝ) := by exact_mod_cast hp0
  have hh := raw_fields s p
  dsimp only at hh
  obtain ⟨hv0,hv1,hk0,hk1⟩ := hh
  have hfv : 0 ≤ vFactor p := by unfold vFactor; positivity
  constructor
  · rw [hv0]
    have h := div_le_div_of_nonneg_right (floor_le (s.vlo*(p-1)) p hp0) Spos.le
    push_cast at h
    have he : (s.vlo:ℝ)*((p-1:ℕ):ℝ)/p/scale = (s.vlo:ℝ)/scale*vFactor p := by unfold vFactor; ring
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right H.1 hfv)
  · constructor
    · rw [hv1]
      have h := div_le_div_of_nonneg_right (ceil_ge (s.vhi*(p-1)) p hp0) Spos.le
      push_cast at h
      have he : (s.vhi:ℝ)*((p-1:ℕ):ℝ)/p/scale = (s.vhi:ℝ)/scale*vFactor p := by unfold vFactor; ring
      rw [he] at h
      exact (mul_le_mul_of_nonneg_right H.2.1 hfv).trans h
    · unfold kFactor
      by_cases h : 600<p
      · rw [ite_eq_left h,hk0,hk1,ite_eq_left h,ite_eq_left h]
        have hl := div_le_div_of_nonneg_right (floor_le (64*scale) (1000*p) (by omega)) Spos.le
        have hu := div_le_div_of_nonneg_right (ceil_ge (64*scale) (1000*p) (by omega)) Spos.le
        push_cast at hl hu ⊢
        have e : (64:ℝ)*scale/(1000*(p:ℝ))/scale = (64/1000)/(p:ℝ) := by
          field_simp [Spos.ne',hp1.ne']
        rw [e] at hl hu
        simp only [add_div]
        constructor <;> linarith only [H.2.2.1,H.2.2.2,hl,hu]
      · rw [ite_eq_right h,hk0,hk1,ite_eq_right h,ite_eq_right h,Nat.add_zero,Nat.add_zero,add_zero]
        exact H.2.2

theorem VKBound.run {s : RawState} {v k : ℝ} (H : VKBound s v k)
    {ps : List ℕ} (hp : ∀ p ∈ ps, 2 ≤ p) :
    VKBound (numericalPage s ps).1 (v*realV ps) (k+realK ps) := by
  induction ps generalizing s v k with
  | nil => simpa [realV,realK,numericalPage] using H
  | cons p ps ih =>
    have hh := ih (H.step (hp p (by simp))) (fun a ha ↦ hp a (by simp [ha]))
    simpa [realV,realK,numericalPage,mul_assoc,add_assoc] using hh

theorem initial_sound (ps : List ℕ) (hp : ∀ p ∈ ps, 2 ≤ p) :
    VKBound (numericalPage initial ps).1 (realV ps) (realK ps) := by
  have h : VKBound initial 1 0 := by norm_num [VKBound,initial,scale,Erdos708.Slim.S]
  simpa using h.run hp

theorem numerical_step_ok {s : RawState} {a b : List ℕ} {p : ℕ}
    (H : (numericalPage s (a++p::b)).2 = true) :
    (rawStep (numericalPage s a).1 p).2 = true := by
  rw [numerical_append] at H
  simp only [numericalPage, Bool.and_eq_true] at H
  exact H.2.1

end
end Erdos708.ElementaryRamp
