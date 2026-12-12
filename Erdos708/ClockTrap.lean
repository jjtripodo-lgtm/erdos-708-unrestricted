module
public import Erdos708.ClockDyadic
public import Erdos708.ClockGradient
public import Erdos708.SlimTrap

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section

/-- Mean-value secants of the delay equations and midpoint bounds on each
smooth child cell. These do not refer to the grid or to the trapezoid. -/
def Secants (g f : ℝ → ℝ) : Prop :=
  ∀ i u v, leftEnd i ≤ u → u ≤ v →
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      u*level g f i u - v*level g f i v = (v-u)*level g f (!i) z

def Midpoints (g f : ℝ → ℝ) : Prop :=
  ∀ i a b, 1 ≤ a → a ≤ b → (b ≤ 2 ∨ 2 ≤ a) →
    0 ≤ level g f i a + level g f i b - 2*level g f i ((a+b)/2) ∧
    level g f i a + level g f i b - 2*level g f i ((a+b)/2) ≤ (b-a)^2

namespace Delay
variable {g f : ℝ → ℝ}

theorem mono_one (P : Delay g f) (i : Bool) {u v : ℝ} (h1 : 1 ≤ u) (hu : u ≤ v) :
    level g f i v ≤ level g f i u := by
  cases i
  · exact P.lower_mono _ _ hu
  · exact P.upper_mono _ _ (by linarith) hu

theorem band_of_mid (P : Delay g f) (R : Secants g f) (M : Midpoints g f)
    (i : Bool) {a b : ℝ} (ha : 2 ≤ a) (hc : b ≤ 3 ∨ 3 ≤ a) :
    Band (fun x ↦ x*level g f i x) (fun x ↦ level g f (!i) (x-1)) a b where
  sec := by
    intro x y hx hxy _
    have h1 : leftEnd i ≤ x := by cases i <;> norm_num [leftEnd] <;> linarith
    obtain ⟨z,hl,hu,he⟩ := R i x y h1 hxy
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_left (P.mono_one _ (by linarith) hu) (sub_nonneg.mpr hxy),
      mul_le_mul_of_nonneg_left (P.mono_one _ (by linarith) hl) (sub_nonneg.mpr hxy)⟩
  mid := by
    intro x y hx hxy hy
    have h2 : y-1 ≤ 2 ∨ 2 ≤ x-1 := by
      rcases hc with h|h
      · left; linarith
      · right; linarith
    have h3 := M (!i) (x-1) (y-1) (by linarith) (by linarith) h2
    rw [show (x-1+(y-1))/2 = (x+y)/2-1 by ring,show y-1-(x-1)=y-x by ring] at h3
    exact h3

theorem trapezoid (P : Delay g f) (R : Secants g f) (M : Midpoints g f)
    (i : Bool) : Trap (level g f i) (level g f (!i)) := by
  intro n hn _
  have ha : 2 ≤ grid n :=
    (show 2 ≤ grid 800 by norm_num [grid]).trans (grid_mono hn)
  have hb : grid (n+1) ≤ 3 ∨ 3 ≤ grid n := by
    rcases le_or_gt 1200 n with h | h
    · exact Or.inr ((show 3 ≤ grid 1200 by norm_num [grid]).trans (grid_mono h))
    · exact Or.inl ((grid_mono (show n+1 ≤ 1200 by omega)).trans (by norm_num [grid]))
  have h := (P.band_of_mid R M i ha hb).trapezoid (grid_mono (Nat.le_succ _))
  unfold gap at h
  dsimp only at h
  rw [grid_prev (by omega : 400 ≤ n),grid_prev (by omega : 400 ≤ n+1),
      show n+1-400=n-400+1 by omega] at h
  have hdiff : grid (n+1)-grid n = 1/400 := by
    unfold grid
    push_cast
    ring
  rw [hdiff] at h
  have ha' : (n:ℝ) = 400*grid n := by unfold grid; ring
  have hb' : (n:ℝ)+1 = 400*grid (n+1) := by unfold grid; push_cast; ring
  change (n:ℝ)*level g f i (grid n) -
      (level g f (!i) (grid (n-400)) + level g f (!i) (grid (n-400+1)))/2 ≤
      ((n:ℝ)+1)*level g f i (grid (n+1)) ∧
    ((n:ℝ)+1)*level g f i (grid (n+1)) ≤ (n:ℝ)*level g f i (grid n) -
      (level g f (!i) (grid (n-400)) + level g f (!i) (grid (n-400+1)))/2 + 1/(3*400^2)
  rw [hb',ha']
  constructor <;> linarith only [h.1,h.2]

end Delay
end
end Erdos708.ProductClock
