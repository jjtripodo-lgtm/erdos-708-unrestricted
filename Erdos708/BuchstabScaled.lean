module
public import Erdos708.BuchstabBuild

@[expose] public section

set_option warningAsError true
namespace Erdos708.DelayBuild
open Erdos708.RealPrimitive
noncomputable section

def other (κ : ℝ) (i : Bool) (t : ℝ) : ℝ := levelAt κ (!i) (t-1)

theorem other_cont (κ : ℝ) (i : Bool) : Continuous (other κ i) :=
  (level_cont κ (!i)).comp (continuous_id.sub continuous_const)

theorem initial (κ : ℝ) (i : Bool) {t : ℝ} (ht : t ≤ 2) :
    levelAt κ i t = start κ i t := by
  rw [level_fixed κ i t, grow, ite_eq_left ht]

theorem lower (κ : ℝ) {t : ℝ} (ht : t ≤ 2) : levelAt κ false t = κ :=
  initial κ false ht

theorem upper_first (κ : ℝ) {t : ℝ} (ht : 19/20 ≤ t) (ht' : t ≤ 2) :
    levelAt κ true t = 2/t-κ := by
  rw [initial κ true ht', start, ite_eq_left rfl, max_eq_left (by linarith : 1/2 ≤ t)]

theorem scaled_after (κ : ℝ) (i : Bool) {t : ℝ} (ht : 2 ≤ t) :
    t * levelAt κ i t = 2 * start κ i 2 - (area (other κ i) t - area (other κ i) 2) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [initial κ i le_rfl, sub_self, sub_zero]
  rw [level_fixed κ i t, grow, ite_eq_right (not_le.mpr h), max_eq_left (by linarith : 1 ≤ t),
    mul_div_cancel₀ _ (by linarith : t ≠ 0)]
  simp only [integral, max_eq_left (by linarith : 1 ≤ t), max_eq_left (by norm_num : (1:ℝ) ≤ 2)]
  rfl

theorem scaled_upper (κ : ℝ) {t : ℝ} (ht : 19/20 ≤ t) :
    t * levelAt κ true t = 2 * start κ true 2 -
      (area (other κ true) t - area (other κ true) 2) := by
  rcases le_total 2 t with h|h
  · exact scaled_after κ true h
  obtain ⟨z,⟨_,hz⟩,he⟩ := area_mean (other_cont κ true) (by linarith : 0 ≤ t) h
  have hs : other κ true z = κ := lower κ (by linarith)
  rw [hs] at he
  rw [upper_first κ ht h, mul_sub, mul_div_cancel₀ _ (by linarith : t ≠ 0)]
  have h2 : start κ true 2 = 1-κ := by norm_num [start]
  rw [h2]
  linarith

theorem upper (κ : ℝ) {t : ℝ} (ht : 19/20 ≤ t) (ht' : t ≤ 3) :
    levelAt κ true t + κ = 2/t := by
  rcases le_total t 2 with h|h
  · rw [upper_first κ ht h, sub_add_cancel]
  obtain ⟨z,⟨_,hz⟩,he⟩ := area_mean (other_cont κ true) (by norm_num : (0:ℝ) ≤ 2) h
  have hs : other κ true z = κ := lower κ (by linarith)
  rw [hs] at he
  have h2 : start κ true 2 = 1-κ := by norm_num [start]
  have hu := scaled_upper κ ht
  rw [h2] at hu
  rw [eq_div_iff (by linarith : t ≠ 0)]
  linarith

end
end Erdos708.DelayBuild
