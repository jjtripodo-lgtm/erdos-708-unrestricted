module
public import Erdos708.BuchstabVariation
public import Erdos708.ClockDelay

@[expose] public section


/-!
Positivity of both delayed sieve profiles, using finite secants.
The rolling mean gives strict positivity of the sum on consecutive unit bands.
A nonpositive profile would then remain negative at scale 1/t, incompatible
with the elementary dyadic bound on the centered Buchstab function.
-/
set_option warningAsError true
namespace Erdos708.ProductClock
open Erdos708.Buchstab
noncomputable section

def mass (g f : ℝ → ℝ) (t : ℝ) : ℝ := t*(g t+f t)

def centered (g f : ℝ → ℝ) (κ t : ℝ) : ℝ := κ - (g t-f t)/2

structure Equations (g f : ℝ → ℝ) (κ : ℝ) : Prop where
  lower : ∀ t : ℝ, t ≤ 2 → g t = κ
  upper : ∀ t : ℝ, 19/20 ≤ t → t ≤ 3 → f t + κ = 2/t
  step : ∀ i u v, leftEnd i ≤ u → u ≤ v →
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      u*level g f i u - v*level g f i v = (v-u)*level g f (!i) z
  total : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      mass g f u - mass g f v = (v-u)*(g z+f z)
  average : ∀ t : ℝ, 2 ≤ t →
    ∃ z, t-1 < z ∧ z < t ∧ (t-1)*mass g f t = mass g f z
  difference : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      v*centered g f κ v - u*centered g f κ u = (v-u)*centered g f κ z

namespace Equations
variable {g f : ℝ → ℝ} {κ : ℝ} (P : Equations g f κ)
include P

theorem initial_sum {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2) :
    g t+f t = 2/t := by
  rw [P.lower t ht', add_comm]
  exact P.upper t (by linarith) (by linarith)

theorem buchstab : Equation (centered g f κ) where
  secant := P.difference
  initial t ht ht' := by
    have h : t*(g t+f t) = 2 := by
      rw [P.initial_sum ht ht', mul_div_cancel₀ _ (by linarith : t ≠ 0)]
    unfold centered
    rw [P.lower _ ht'] at h ⊢
    linarith

theorem constant_bounds (hc : EulerValue κ) : 1/2 ≤ κ ∧ κ ≤ 3/4 := by
  have h2 : centered g f κ (1+1) = 1/2 := by
    have h := P.buchstab.initial (1+1) (by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith
  have h : ∀ ε : ℝ, 0 < ε → 1/2-ε ≤ κ ∧ κ ≤ 3/4+ε := by
    intro ε hε
    obtain ⟨t,ht,hk⟩ := approaches P.buchstab.control hc (1+1) ε hε
    have hs := P.buchstab.shrink (a:=1) le_rfl P.buchstab.initial_band t ht
    rw [h2, abs_le] at hs
    rw [abs_le] at hk
    constructor <;> linarith
  constructor
  · by_contra! h0
    linarith [(h ((1/2-κ)/2) (by linarith)).1]
  · by_contra! h0
    linarith [(h ((κ-3/4)/2) (by linarith)).2]

theorem mass_first {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2) : mass g f t = 2 := by
  rw [mass, P.initial_sum ht ht', mul_div_cancel₀ _ (by linarith : t ≠ 0)]

theorem sum_pos {t : ℝ} (ht : 1 ≤ t) : 0 < g t+f t := by
  have go : ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x → x ≤ 2+n → 0 < g x+f x := by
    intro n
    induction n with
    | zero =>
      intro x hx hx'
      rw [P.initial_sum hx (by simpa using hx')]
      exact div_pos (by norm_num) (by linarith)
    | succ n ih =>
      intro x hx hx'
      by_cases h0 : x ≤ 2+n
      · exact ih x hx h0
      push_cast at hx'
      have h2 : 2 ≤ x := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
      obtain ⟨z,hz,hz',he⟩ := P.average x h2
      by_contra! he0
      have hneg : mass g f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) he0
      have hle : mass g f z ≤ mass g f x := by
        rw [← he]
        linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x-2) hneg]
      by_cases h1 : z ≤ 2+n
      · have hpos : 0 < mass g f z := mul_pos (by linarith) (ih z (by linarith) h1)
        linarith
      · obtain ⟨r,hr,hr',hf⟩ := P.total z x (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) hz'.le
        have hpos := ih r (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) (by linarith)
        linarith [mul_pos (sub_pos.mpr hz') hpos]
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact go n t ht (by linarith)

theorem mass_mono {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v) :
    mass g f v ≤ mass g f u := by
  have h : ∀ t, 2 ≤ t → t ≤ v → mass g f v ≤ mass g f t := by
    intro t ht ht'
    obtain ⟨z,hz,_,he⟩ := P.total t v ht ht'
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr ht') (P.sum_pos (by linarith : 1 ≤ z)).le)
  rcases le_total 2 u with he|he
  · exact h u he hv
  rw [P.mass_first hu he]
  rcases le_total 2 v with he'|he'
  · simpa [P.mass_first (by norm_num : (1:ℝ) ≤ 2) le_rfl] using h 2 le_rfl he'
  · exact le_of_eq (P.mass_first (hu.trans hv) he')

theorem tail {t : ℝ} (ht : 2 ≤ t) : t*(g t+f t) ≤ g (t-1)+f (t-1) := by
  obtain ⟨z,hz,_,he⟩ := P.average t ht
  change mass g f t ≤ _
  apply le_of_mul_le_mul_left _ (by linarith : 0 < t-1)
  rw [he]
  exact P.mass_mono (by linarith) hz.le


omit P in
theorem half_power {n : ℕ} (hn : 3 ≤ n) : (n:ℝ)^2 * (1/2:ℝ)^n ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    have h : ((n:ℝ)+1)^2 ≤ 2*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-3)]
    push_cast
    rw [pow_succ (1/2:ℝ)]
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1/2:ℝ)^n)]

theorem near_nonnegative (hc : EulerValue κ) (i : Bool) {x ε : ℝ} (hx : 2 ≤ x) (hε : 0 < ε) :
    ∃ v : ℝ, x ≤ v ∧ -ε < v*level g f i v := by
  obtain ⟨n,hn⟩ := exists_nat_gt (x+3+2/ε)
  have h0 : 0 < 2/ε := by positivity
  have h3 : 3 ≤ n := by exact_mod_cast (show (3:ℝ) ≤ n by linarith)
  have hp : (0:ℝ) < n := by linarith
  have he : (n:ℝ)*(1/2:ℝ)^n < ε := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [half_power h3, (div_lt_iff₀ hε).mp (show 2/ε < n by linarith)]
  have ha := abs_le.mp (P.buchstab.euler_ray hc (by omega : 1 ≤ n) le_rfl)
  unfold centered at ha
  have hs := P.sum_pos (by linarith : (1:ℝ) ≤ n)
  have hb : -(1/2:ℝ)^n ≤ level g f i n := by
    cases i <;> simp only [level, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  refine ⟨n,by linarith,?_⟩
  linarith [mul_le_mul_of_nonneg_left hb hp.le]

theorem opp_positive {i : Bool} {t : ℝ} (ht : 1 ≤ t) (h : level g f i t ≤ 0) :
    0 < level g f (!i) t := by
  have hs := P.sum_pos ht
  cases i <;> simp [level] at h ⊢ <;> linarith

/-- If one level vanishes, the other stays positive, so that the first level
multiplied by t strictly decreases. This contradicts the dyadic estimate. -/
theorem no_zero (hc : EulerValue κ) (i : Bool) (t : ℝ) (ht : 2 ≤ t)
    (hprev : ∀ y, t-1 ≤ y → y ≤ t → 0 < level g f (!i) y) :
    0 < level g f i t := by
  by_contra! h0
  have hs : leftEnd i ≤ t := by cases i <;> norm_num [leftEnd] <;> linarith
  have hneg : t*level g f i t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0
  have go : ∀ n : ℕ, ∀ y : ℝ, t-1 ≤ y → y ≤ t+n → 0 < level g f (!i) y := by
    intro n
    induction n with
    | zero => simpa using hprev
    | succ n ih =>
      intro y hy hy'
      push_cast at hy'
      rcases le_total y t with h|h
      · exact hprev y hy h
      obtain ⟨z,hz,hz',he⟩ := P.step i t y hs h
      have hz0 := ih z hz (by linarith)
      apply P.opp_positive (by linarith)
      apply le_of_mul_le_mul_left _ (by linarith : 0 < y)
      linarith [mul_nonneg (sub_nonneg.mpr h) hz0.le]
  have hall : ∀ z : ℝ, t-1 ≤ z → 0 < level g f (!i) z := by
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt z
    exact go n z hz (by linarith)
  obtain ⟨z,hz,_,he⟩ := P.step i t (t+1) hs (by linarith)
  have he' : (t+1)*level g f i (t+1) < 0 := by linarith [hall z hz]
  obtain ⟨v,hv,hv'⟩ := P.near_nonnegative hc i (x:=t+1)
    (by linarith) (neg_pos.mpr he')
  obtain ⟨u,hu,_,hu'⟩ := P.step i (t+1) v (by linarith) hv
  linarith [mul_nonneg (sub_nonneg.mpr hv) (hall u (by linarith)).le]

theorem positive (hc : EulerValue κ) (i : Bool) (t : ℝ)
    (ht : 19/20 ≤ t) : 0 < level g f i t := by
  have go : ∀ n : ℕ, ∀ j : Bool, ∀ x : ℝ, 19/20 ≤ x → x ≤ 2+n →
      0 < level g f j x := by
    intro n
    induction n with
    | zero =>
      intro j x hx hx'
      have hx2 : x ≤ 2 := by simpa using hx'
      obtain ⟨h1,h2⟩ := P.constant_bounds hc
      cases j
      · change 0 < g x
        rw [P.lower x hx2]
        linarith
      · change 0 < f x
        have h := P.upper x hx (by linarith)
        have hu : 1 ≤ 2/x := (one_le_div (by linarith : 0 < x)).mpr hx2
        linarith
    | succ n ih =>
      intro j x hx hx'
      push_cast at hx'
      by_cases h : x ≤ 2+n
      · exact ih j x hx h
      have h2 : 2 ≤ x := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
      by_contra! hfail
      apply (not_lt_of_ge hfail)
      apply P.no_zero hc j x h2
      intro y hy hy'
      by_cases hl : y ≤ 2+n
      · exact ih (!j) y (by linarith) hl
      by_contra! hf
      have hyp : 0 < y := by linarith
      -- A zero in the same band is ruled out by the opposite's subsequent descent.
      have hu : leftEnd (!j) ≤ y := by
        cases j <;> norm_num [leftEnd] <;> linarith [(Nat.cast_nonneg (α:=ℝ) n)]
      obtain ⟨r,hr,hr',he'⟩ := P.step (!j) y x hu hy'
      have hr0 := ih (!(!j)) r (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) (by linarith)
      have hs : level g f (!j) x ≤ 0 := by
        apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
        linarith [mul_nonpos_of_nonneg_of_nonpos hyp.le hf, mul_nonneg (sub_nonneg.mpr hy') hr0.le]
      have hx0 := P.opp_positive (by linarith : 1 ≤ x) hs
      rw [Bool.not_not] at hx0
      exact (not_lt_of_ge hfail) hx0
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact go n i t ht (by linarith)

end Equations
end
end Erdos708.ProductClock
