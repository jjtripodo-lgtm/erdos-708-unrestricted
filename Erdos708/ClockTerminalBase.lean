module
public import Erdos708.ClockTerminalCells
public import Erdos708.ClockDelay

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Erdos708.Slim Set
noncomputable section

namespace Delay
variable {g f : ℝ → ℝ} {t : ℝ}

theorem weighted (P : Delay g f) (i : Bool) (ht : 3 ≤ t) :
    t*level g f i t ≤ 3*level g f i 3 := by
  have he : leftEnd i ≤ 3 := by cases i <;> norm_num [leftEnd]
  apply descent (F := fun x ↦ x*level g f i x) ht
  · intro x hx
    have h1 := P.pos (he.trans hx.1)
    refine ⟨level g f i x,h1,?_⟩
    intro y hy
    have h2 := P.mono (he.trans hy.1) hy.2
    have hy0 : 0 ≤ y := by linarith only [hy.1]
    linarith only [mul_le_mul_of_nonneg_left h2 hy0]
  · intro x hx
    have h0 : 0 < x := by linarith only [hx.1]
    have h1 := he.trans hx.1
    have h2 := P.opp_pos (i := i) (t := x-1) (by linarith only [h1])
    have h3 : 0 < slope g f i x - level g f i x/x := by
      rw [slope_eq h1,←sub_div]
      exact div_pos (by linarith only [h2]) h0
    obtain ⟨δ,hδ,hg⟩ := P.right i x h1 _ h3
    obtain ⟨y,hl,hu⟩ := exists_between (lt_min hx.2 (lt_add_of_pos_right x hδ))
    obtain ⟨hu1,hu2⟩ := lt_min_iff.mp hu
    refine ⟨y,⟨hl,hu1.le⟩,?_⟩
    have h4 := hg y ⟨hl,hu2⟩
    rw [sub_sub_cancel] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 h0.le
    rw [←mul_assoc, mul_div_cancel₀ _ h0.ne'] at h5
    linarith only [h5,mul_le_mul_of_nonneg_left (P.mono h1 hl.le) (sub_nonneg.mpr hl.le)]

theorem three (P : Delay g f) (B : GridBounds g f) (ht : 3 ≤ t) :
    t*(g t+f t) ≤ 615/1000 := by
  have h1 := P.weighted false ht
  have h2 := P.weighted true ht
  have he : (1200:ℝ)/400 = 3 := by norm_num
  have hg : (S:ℝ)*g 3 ≤ D1 1200 := by
    simpa only [Nat.cast_ofNat,he] using (B.minus 1200 (by decide)).2
  have hf : (S:ℝ)*f 3 ≤ A1 1200 := by
    simpa only [Nat.cast_ofNat,he] using (B.plus 1200 (by decide) (by decide)).2
  have hz : (1000:ℝ)*3*((D1 1200:ℝ)+A1 1200) ≤ 615*S := by
    exact_mod_cast terminal_pass.2.1
  have h3 : 3*(g 3+f 3) ≤ 615/1000 := by
    apply le_of_mul_le_mul_left _ Spos
    linarith only [hz,hg,hf]
  change t*g t ≤ 3*g 3 at h1
  change t*f t ≤ 3*f 3 at h2
  linarith only [h1,h2,h3]

theorem two_slope (P : Delay g f) (hk : g 2 ≤ 57/100) (ht : 2 ≤ t)
    (ht' : t ≤ 201/100) : 69/100 < slope g f false t := by
  have ht0 : 0 < t := by linarith
  rw [slope_eq (i := false) ht]
  apply (lt_div_iff₀ ht0).mpr
  change 69/100*t < g t + f (t-1)
  have h1 := P.first (t-1) (by linarith) (by linarith)
  rw [P.cap _ (by linarith)] at h1
  have h2 : 198/100 ≤ 2/(t-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  linarith only [hk,h1,h2,ht',P.lower_pos t]

theorem two_band (P : Delay g f) (hk : g 2 ≤ 57/100) (ht : 2 ≤ t)
    (ht' : t ≤ 201/100) : 138/100*(t-2) ≤ t*(g 2-g t) := by
  have h1 : g t+69/100*t ≤ g 2 + 69/100*2 := by
    apply descent (F := fun u ↦ g u+69/100*u) ht
    · intro x hx
      refine ⟨69/100,by norm_num,?_⟩
      intro y hy
      linarith only [P.lower_mono _ _ hy.2]
    · intro x hx
      have h2 := P.two_slope hk hx.1 (hx.2.le.trans ht')
      obtain ⟨δ,hδ,hg⟩ := P.right false x hx.1 _ (sub_pos.mpr h2)
      obtain ⟨y,hl,hu⟩ := exists_between (lt_min hx.2 (lt_add_of_pos_right x hδ))
      obtain ⟨hu1,hu2⟩ := lt_min_iff.mp hu
      refine ⟨y,⟨hl,hu1.le⟩,?_⟩
      have h3 := hg y ⟨hl,hu2⟩
      rw [sub_sub_cancel] at h3
      change 69/100*(y-x) ≤ g x-g y at h3
      linarith only [h3]
  linarith only [h1,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (P.lower_mono _ _ ht))]

end Delay
end
end Erdos708.ProductClock
