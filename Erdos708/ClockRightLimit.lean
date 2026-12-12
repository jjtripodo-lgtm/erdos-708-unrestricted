module
public import Erdos708.ClockLocal

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Set
noncomputable section

/-- Right limit, sufficient for the signed clock even at its knots. -/
def RL (F : ℝ → ℝ) (x L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioo x (x+δ), |F y - L| ≤ ε

def rate (F : ℝ → ℝ) (x y : ℝ) := (F y-F x)/(y-x)
def Jet (F : ℝ → ℝ) (x d : ℝ) := RL (rate F x) x d

namespace RL
variable {F G : ℝ → ℝ} {x u v : ℝ}

theorem congr (P : RL F x u) (he : ∀ y, x < y → G y = F y) : RL G x u := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := P ε hε
  exact ⟨δ,hδ,fun y hy ↦ by rw [he y hy.1]; exact h y hy⟩

theorem constant (x u : ℝ) : RL (fun _ ↦ u) x u := by
  intro ε hε
  exact ⟨1,by norm_num,fun _ _ ↦ by simp [hε.le]⟩

theorem identity (x : ℝ) : RL (fun y ↦ y) x x := by
  intro ε hε
  refine ⟨ε,hε,fun y hy ↦ ?_⟩
  rw [abs_of_pos (sub_pos.mpr hy.1)]
  linarith only [hy.2]

theorem nearby (P : RL F x u) (Q : RL G x v) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioo x (x+δ), |F y-u| ≤ ε ∧ |G y-v| ≤ ε := by
  obtain ⟨r,hr,hF⟩ := P ε he
  obtain ⟨s,hs,hG⟩ := Q ε he
  refine ⟨min r s,lt_min hr hs,fun y hy ↦ ?_⟩
  exact ⟨hF y ⟨hy.1,hy.2.trans_le (by linarith only [min_le_left r s])⟩,
    hG y ⟨hy.1,hy.2.trans_le (by linarith only [min_le_right r s])⟩⟩

theorem add (P : RL F x u) (Q : RL G x v) : RL (fun y ↦ F y+G y) x (u+v) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := P.nearby Q (show 0 < ε/2 by positivity)
  refine ⟨δ,hδ,fun y hy ↦ ?_⟩
  obtain ⟨h1,h2⟩ := h y hy
  rw [show F y+G y-(u+v)=(F y-u)+(G y-v) by ring]
  exact (abs_add_le _ _).trans (by linarith only [h1,h2])

theorem neg (P : RL F x u) : RL (fun y ↦ -F y) x (-u) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := P ε hε
  refine ⟨δ,hδ,fun y hy ↦ ?_⟩
  rw [show -F y - -u = -(F y-u) by ring,abs_neg]
  exact h y hy

theorem mul (P : RL F x u) (Q : RL G x v) : RL (fun y ↦ F y*G y) x (u*v) := by
  intro ε hε
  let A := 1+|u|+|v|
  have hp : 0 < A := by unfold A; positivity
  let d := min 1 (ε/A)
  have hd : 0 < d := lt_min (by norm_num) (div_pos hε hp)
  obtain ⟨δ,hδ,h⟩ := P.nearby Q hd
  refine ⟨δ,hδ,fun y hy ↦ ?_⟩
  obtain ⟨h1,h2⟩ := h y hy
  have hg : |G y| ≤ 1+|v| := by
    have hh := abs_add_le (G y-v) v
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add_left (h2.trans (min_le_left _ _)) _)
  rw [show F y*G y-u*v=(F y-u)*G y+u*(G y-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h3 : d*A ≤ ε := (le_div_iff₀ hp).mp (min_le_right _ _)
  unfold A at h3
  linarith only [mul_le_mul h1 hg (abs_nonneg _) hd.le,
    mul_le_mul_of_nonneg_left h2 (abs_nonneg u),h3]

theorem reciprocal (h : 0 < x) : RL (fun y ↦ 1/y) x (1/x) := by
  intro ε hε
  refine ⟨ε*x^2,by positivity,fun y hy ↦ ?_⟩
  have hy' := h.trans hy.1
  rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le h hy.1.le)),neg_sub]
  have hp : 0 < x*y := by positivity
  rw [show 1/x-1/y=(y-x)/(x*y) by field_simp]
  apply (div_le_iff₀ hp).mpr
  linarith only [hy.2,mul_le_mul_of_nonneg_left hy.1.le (mul_pos hε h).le]

theorem comp (P : RL F u v) (Q : RL G x u) (h : ∀ y, x < y → u < G y) :
    RL (fun y ↦ F (G y)) x v := by
  intro ε hε
  obtain ⟨δ,hδ,hF⟩ := P ε hε
  obtain ⟨r,hr,hG⟩ := Q (δ/2) (by positivity)
  refine ⟨r,hr,fun y hy ↦ hF (G y) ⟨h y hy.1,?_⟩⟩
  linarith only [(abs_le.mp (hG y hy)).2,hδ]

end RL
end
end Erdos708.ProductClock
