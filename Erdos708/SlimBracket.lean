module
public import Erdos708.SlimShort
public import Erdos708.SlimClockRough
public import Erdos708.SlimBoundary
public import Erdos708.ClockSampling

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section

variable {κ a w : ℝ} {j n : ℕ}

theorem kl_pos : 0 < (kl:ℝ) := by exact_mod_cast (by decide : 0 < kl)
theorem kh_pos : 0 < (kh:ℝ) := by exact_mod_cast (by decide : 0 < kh)

/-- Reciprocal clock interval after the last table row. -/
structure Bracket (a : ℝ) : Prop where
  lo : (table 108).lo / (kh:ℝ) ≤ a
  hi : a ≤ (table 108).hi / (kl:ℝ)
  low : 1/10 < a
  high : a < 1/6

theorem bracket {L : ℝ → ℝ} (X : Interpreted L (table 108))
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) :
    Bracket (density 600 / κ) := by
  have hS := S_pos
  have h0 := kl_pos.trans_le hk.1
  have hκ := pos_of_mul_pos_right h0 hS.le
  have e : density 600 = density (table 108).p := by
    have he : (table 108).p = 599 := by decide
    have h6 : ¬Nat.Prime 600 := fun hp ↦ (by decide : (2:ℕ) ≠ 600)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by decide))
    exact (density.eq_2 _).trans ((ite_eq_right h6).trans (congrArg density he.symm))
  have h₁ : (table 108).lo / (kh:ℝ) ≤ density 600 / κ := by
    rw [e]
    have h := (div_le_iff₀ hS).mp X.lo
    apply (div_le_div_iff₀ kh_pos hκ).mpr
    exact (mul_le_mul_of_nonneg_right h hκ.le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk.2 (density_pos _).le)
  have h₂ : density 600 / κ ≤ (table 108).hi / (kl:ℝ) := by
    rw [e]
    have h := (le_div_iff₀ hS).mp X.hi
    apply (div_le_div_iff₀ hκ kl_pos).mpr
    apply le_trans (mul_le_mul_of_nonneg_left hk.1 (density_pos _).le)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h hκ.le
  have l : (kh:ℝ) < 10*(table 108).lo := by exact_mod_cast (by decide : kh < 10*(table 108).lo)
  have u : 6*((table 108).hi:ℝ) < kl := by exact_mod_cast (by decide : 6*(table 108).hi < kl)
  exact ⟨h₁,h₂,lt_of_lt_of_le ((lt_div_iff₀ kh_pos).mpr (by linarith only [l])) h₁,
    lt_of_le_of_lt h₂ ((div_lt_iff₀ kl_pos).mpr (by linarith only [u]))⟩

theorem Bracket.nonneg (H : Bracket a) (hw : 19/20 ≤ time (w+1/5) a) : 0 ≤ w := by
  have h0 := H.low
  have h1 := H.high
  unfold time at hw
  by_contra! h
  nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < a) h]

theorem Bracket.index (H : Bracket a) (hw : 0 ≤ w)
    (hj : 4*w < (j:ℝ)+1) :
    time (w+1/5) a ≤ grid (bndIndex j) := by
  let u := (table 108).hi
  let z : ℝ := u / (kl:ℝ)
  have hk := kl_pos
  have hz : a ≤ z := H.hi
  have ha := H.low
  have ha' : 0 < a := by linarith only [ha]
  have hz' := ha'.trans_le hz
  have h := up_ge (G*u*(5*kl*(j+1)+4*kl+160*u)) (show 0 < 20*kl^2 by decide)
  have hcast : (400:ℝ)*u*(5*kl*(j+1)+4*kl+160*u)/(20*kl^2) ≤ bndIndex j := by
    unfold bndIndex G
    unfold G at h
    push_cast at h
    exact h
  unfold grid time
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<400)).mpr
  refine le_trans ?_ hcast
  have hq := mul_le_mul hz (by linarith only [hj,hz] :
      w+1/5+8*a ≤ ((j:ℝ)+1)/4+1/5+8*z) (by positivity) hz'.le
  apply le_trans (mul_le_mul_of_nonneg_right hq (by norm_num : (0:ℝ) ≤ 400))
  unfold z
  apply le_of_eq
  field_simp
  ring

end
end Erdos708.Slim
