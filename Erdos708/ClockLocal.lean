module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Set
noncomputable section

/-- Local strict descent and a one-sided secant bound suffice;
ordinary differentiability at breakpoints is not required. -/
theorem descent {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (left : ∀ x ∈ Icc a b, ∃ M : ℝ, 0 < M ∧
      ∀ y ∈ Icc a x, F x ≤ F y + (x-y)*M)
    (right : ∀ x ∈ Ico a b, ∃ y ∈ Ioc x b, F y ≤ F x) :
    F b ≤ F a := by
  let S := {y | y ∈ Icc a b ∧ F y ≤ F a}
  have ma : a ∈ S := ⟨⟨le_rfl,hab⟩, le_rfl⟩
  have ne : S.Nonempty := ⟨a,ma⟩
  have up : BddAbove S := ⟨b,fun _ h ↦ h.1.2⟩
  have ha : a ≤ sSup S := le_csSup up ma
  have hb : sSup S ≤ b := csSup_le ne fun _ h ↦ h.1.2
  have htop : F (sSup S) ≤ F a := by
    obtain ⟨M,hM,hm⟩ := left (sSup S) ⟨ha,hb⟩
    by_contra! hg
    have hp : 0 < (F (sSup S) - F a) / M := div_pos (by linarith) hM
    obtain ⟨y,hy,hy'⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup S) hp)
    have hq := hm y ⟨hy.1.1,le_csSup up hy⟩
    have hk : (sSup S-y)*M < F (sSup S) - F a :=
      (lt_div_iff₀ hM).mp (by linarith)
    linarith [hy.2]
  rcases hb.eq_or_lt with he | hlt
  · rwa [← he]
  · obtain ⟨y,hy,hy'⟩ := right _ ⟨ha,hlt⟩
    have hit : y ∈ S := ⟨⟨ha.trans hy.1.le,hy.2⟩,hy'.trans htop⟩
    exact (not_lt_of_ge (le_csSup up hit) hy.1).elim

def time (w z : ℝ) : ℝ := z * (w + 8*z)
def charge (g h : ℝ → ℝ) (w z : ℝ) : ℝ :=
  z * g (time w z) + z^3 * h (time w z)

/-- A lower bound on a one-sided rate of decay. -/
def falls (g : ℝ → ℝ) (t m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ Ioo t (t+δ), (m-ε)*(u-t) ≤ g t - g u

theorem time_up {w z y : ℝ} (hz : 0 < z) (ht : 0 < time w z)
    (hy : z ≤ y) : time w z ≤ time w y := by
  unfold time at *
  have hk : 0 < w+8*z := pos_of_mul_pos_right ht hz.le
  exact mul_le_mul hy (by linarith) hk.le (hz.le.trans hy)

theorem left_charge {g h : ℝ → ℝ} {w z y : ℝ} (hy : 0 < y) (hyz : y ≤ z)
    (hg : g (time w z) ≤ g (time w y)) (hh : h (time w z) ≤ h (time w y))
    (hh0 : 0 ≤ h (time w z)) :
    charge g h w z ≤ charge g h w y +
      (z-y) * (g (time w z) + 3*z^2*h (time w z)) := by
  have hy3 : 0 ≤ y^3 := by positivity
  have hp : 0 ≤ (z-y)^2 * (2*z+y) * h (time w z) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hh0
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left hg hy.le, mul_le_mul_of_nonneg_left hh hy3,hp]

theorem right_charge {g h : ℝ → ℝ} {w x y m k ε : ℝ} (hx : 0 < x) (hd : x < y)
    (he : y-x ≤ ε) (he1 : ε ≤ 1)
    (hg : g (time w y) ≤ g (time w x)) (hh : h (time w y) ≤ h (time w x))
    (hh0 : 0 ≤ h (time w x))
    (hg' : (m-ε)*(time w y-time w x) ≤ g (time w x)-g (time w y))
    (hh' : (k-ε)*(time w y-time w x) ≤ h (time w x)-h (time w y))
    (hpos : 0 ≤ m + x^2*k - ε*(1+x^2)) :
    charge g h w y - charge g h w x ≤ (y-x) *
     (g (time w x) + 3*x^2*h (time w x) -
       (time w x+8*x^2)*(m+x^2*k) +
       ε*((3*x+1)*h (time w x) + (time w x+8*x^2)*(1+x^2))) := by
  have d := sub_pos.mpr hd
  have d3 : 0 ≤ y^3-x^3 := by
    rw [show y^3-x^3=(y-x)*(y^2+y*x+x^2) by ring]
    have hy := hx.trans hd
    positivity
  have dh : y^3-x^3 ≤ (y-x)*(3*x^2+ε*(3*x+1)) := by
    have h1 : (y-x)*(3*x+(y-x)) ≤ ε*(3*x+1) :=
      mul_le_mul he (by linarith) (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left h1 d.le]
  have du : (y-x)*(time w x+8*x^2) ≤ x*(time w y-time w x) := by
    unfold time
    linarith only [mul_nonneg hx.le (sq_nonneg (y-x))]
  have hx3 : 0 ≤ x^3 := by positivity
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left hg d.le, mul_le_mul_of_nonneg_left hh d3,
    mul_le_mul_of_nonneg_left hg' hx.le, mul_le_mul_of_nonneg_left hh' hx3,
    mul_le_mul_of_nonneg_right du hpos, mul_le_mul_of_nonneg_right dh hh0]

theorem choose_gain {x B M R A : ℝ} (hM : 0 < M) (hB : 0 ≤ B) (hA : 0 < A)
    (hR : R < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ M-ε*(1+x^2) ∧ R+ε*(B+A) ≤ 0 := by
  let c := M / (1+x^2)
  let d := (-R) / (B+A)
  have hc : 0 < c := div_pos hM (by positivity)
  have hd : 0 < d := div_pos (by linarith) (by linarith)
  let e := min 1 (min c d)
  have he : 0 < e := lt_min (by norm_num) (lt_min hc hd)
  have h1 : e ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : e ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e,he,min_le_left _ _,sub_nonneg.mpr ((le_div_iff₀ (by positivity)).mp h1),?_⟩
  linarith only [(le_div_iff₀ (show 0 < B+A by linarith)).mp h2]

theorem small_time_step {x w b ε δ : ℝ} (hx : 0 < x) (ht : 0 < time w x)
    (hxb : x < b) (he : 0 < ε) (hd : 0 < δ) :
    ∃ y ∈ Ioc x b, y-x ≤ ε ∧ time w y ∈ Ioo (time w x) (time w x+δ) := by
  have h0 : 0 < w+8*x := pos_of_mul_pos_right ht hx.le
  have ha : 0 < w+8*(x+b) := by linarith
  have h1 : x < min b (min (x+ε) (x+δ/(w+8*(x+b)))) :=
    lt_min hxb (lt_min (lt_add_of_pos_right _ he) (lt_add_of_pos_right _ (div_pos hd ha)))
  obtain ⟨y,hxy,hy⟩ := exists_between h1
  obtain ⟨hyb,hy⟩ := lt_min_iff.mp hy
  obtain ⟨hye,hyd⟩ := lt_min_iff.mp hy
  refine ⟨y,⟨hxy,hyb.le⟩,by linarith,?_⟩
  have hdu : (y-x)*(w+8*(x+b)) < δ := (lt_div_iff₀ ha).mp (by linarith)
  have hdl := mul_pos (sub_pos.mpr hxy) (show 0 < w+8*(x+y) by linarith)
  have hdup := mul_le_mul_of_nonneg_left
    (show w+8*(x+y) ≤ w+8*(x+b) by linarith) (sub_pos.mpr hxy).le
  unfold time
  constructor <;> linarith only [hdu,hdl,hdup]

/-- A reciprocal-clock step derived from pointwise one-sided slopes. The
only analytic input is local, and includes breakpoints via right slopes. -/
theorem clock_descent {g h : ℝ → ℝ} {a b w C : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 0 < time w a) (hc : 0 ≤ C)
    (hg : ∀ u v : ℝ, time w a ≤ u → u ≤ v → g v ≤ g u)
    (hh : ∀ u v : ℝ, time w a ≤ u → u ≤ v → h v ≤ h u)
    (hp : ∀ t : ℝ, time w a ≤ t → 0 ≤ g t ∧ 0 ≤ h t)
    (hlocal : ∀ x ∈ Ico a b, ∃ m k : ℝ,
       falls g (time w x) m ∧ falls h (time w x) k ∧ 0 < m+x^2*k ∧
       g (time w x) + 3*x^2*h (time w x) + C <
       (time w x+8*x^2)*(m+x^2*k)) :
    charge g h w b + (b-a)*C ≤ charge g h w a := by
  let F := fun x ↦ charge g h w x + x*C
  suffices F b ≤ F a by unfold F at this; linarith only [this]
  apply descent hab
  · intro x hx
    have hx0 := ha.trans_le hx.1
    have htx := time_up ha ht hx.1
    obtain ⟨hg0,hh0⟩ := hp _ htx
    refine ⟨g (time w x) + 3*x^2*h (time w x) + C + 1,by positivity,?_⟩
    intro y hy
    have hty := time_up ha ht hy.1
    have hyx := time_up (ha.trans_le hy.1) (ht.trans_le hty) hy.2
    have h1 := left_charge (ha.trans_le hy.1) hy.2 (hg _ _ hty hyx) (hh _ _ hty hyx) hh0
    unfold F
    linarith only [h1,hy.2]
  · intro x hx
    have hx0 := ha.trans_le hx.1
    have htx := time_up ha ht hx.1
    have htx0 := ht.trans_le htx
    have hh0 := (hp _ htx).2
    obtain ⟨m,k,mg,mh,hpos,hgain⟩ := hlocal x hx
    obtain ⟨ε,he,he1,hepos,heg⟩ :=
      choose_gain (x := x) (B := (3*x+1)*h (time w x))
       (A := (time w x+8*x^2)*(1+x^2))
       (R := g (time w x) + 3*x^2*h (time w x) - (time w x+8*x^2)*(m+x^2*k)+C)
       hpos (by positivity) (by positivity) (by linarith only [hgain])
    obtain ⟨dg,hdg,hg'⟩ := mg ε he
    obtain ⟨dh,hdh,hh'⟩ := mh ε he
    obtain ⟨y,hy,hyd,hty⟩ := small_time_step hx0 htx0 hx.2 he (lt_min hdg hdh)
    have ht1 := min_le_left dg dh
    have ht2 := min_le_right dg dh
    have hg1 := hg' _ ⟨hty.1, hty.2.trans_le (by linarith only [ht1])⟩
    have hh1 := hh' _ ⟨hty.1, hty.2.trans_le (by linarith only [ht2])⟩
    have hy1 := right_charge hx0 hy.1 hyd he1 (hg _ _ htx hty.1.le)
      (hh _ _ htx hty.1.le) hh0 hg1 hh1 hepos
    refine ⟨y,hy,?_⟩
    unfold F
    linarith only [hy1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1.le) heg]

end
end Erdos708.ProductClock
