module
public import Erdos708.SlimTail

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {x y : Grid} {L : ℝ → ℝ}

theorem Transition.density_bounds (D : Transition x y) (X : Interpreted L x)
    (hp : y.p.Prime) (he : density (y.p-1) = density x.p) :
    val y.lo ≤ density y.p ∧ density y.p ≤ val y.hi := by
  have hpos : 0 < (y.p:ℝ) := by exact_mod_cast hp.pos
  have mono : Monotone (fun z : ℝ ↦ z - z/y.p) := by
    intro a b hab
    have h1 : 1 ≤ (y.p:ℝ) := by exact_mod_cast hp.one_lt.le
    change a-a/y.p ≤ b-b/y.p
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)]
  rw [density_update hp,he,D.lower,D.upper]
  constructor
  · refine (val_floor _ hp.pos).trans ?_
    rw [val_ratio hp.pos]
    exact mono X.lo
  · refine le_trans ?_ (val_up _ hp.pos)
    rw [val_ratio hp.pos]
    exact mono X.hi

theorem Transition.as_step (D : Transition x y) (X : Interpreted L x)
    (hp : y.p.Prime) (he : density (y.p-1) = density x.p)
    (hz : 0 ≤ L y.p) (hlog : L y.p ≤ val (hiLog y.p))
    (hdiv : ∀ T : ℝ, 0 < T → L (T/y.p) = L T - L y.p) :
    GridStep L 4 192 y.p (jump y.p)
      (fun j ↦ val (x.F j)) (fun j ↦ val (x.U j))
      (fun j ↦ val (y.F j)) (fun j ↦ val (y.U j))
      (val x.F8) (val x.U8) (val y.F8) (val y.U8) := by
  obtain ⟨_,hy⟩ := D.density_bounds X hp he
  have ht := D.tail
  simp only [tailStep,decide_eq_true_eq] at ht
  obtain ⟨hw,hb,hU,hF⟩ := ht
  have hreach : val (hiLog y.p) < 48 := (div_lt_iff₀ S_pos).mpr (by exact_mod_cast hb)
  refine ⟨hw,?_,hdiv,?_,?_,val_nonneg _,val_nonneg _,?_,?_⟩
  · norm_num
    have := val_jump y.p
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro j hj
    have hc := D.cells j hj
    unfold updateCell at hc
    dsimp only at hc
    split at hc
    · obtain ⟨hf,_⟩ := of_decide_eq_true hc
      exact Or.inl (hf.symm ▸ hy)
    · rename_i hn
      obtain ⟨_,hf⟩ := of_decide_eq_true hc
      rw [hf]
      rcases le_total y.hi (x.F j + up (x.U (j-jump y.p)) y.p) with h|h
      · rw [min_eq_left h]
        exact Or.inl hy
      · rw [min_eq_right h,val_add]
        exact Or.inr ⟨le_of_not_gt hn,add_le_add le_rfl (val_up _ hp.pos)⟩
  · intro j hj
    have hc := D.cells j hj
    unfold updateCell at hc
    dsimp only at hc
    split at hc
    · rename_i hs
      obtain ⟨_,hu⟩ := of_decide_eq_true hc
      rw [hu,val_add,ite_eq_left hs,he]
      exact add_le_add le_rfl ((div_le_div_of_nonneg_right X.hi
        (Nat.cast_nonneg _)).trans (val_up _ hp.pos))
    · rename_i hs
      obtain ⟨hu,_⟩ := of_decide_eq_true hc
      rw [hu,val_add,ite_eq_right hs]
      exact add_le_add le_rfl (val_up _ hp.pos)
  · rw [hF,val_add,val_max]
    norm_num
    exact tail_ratio hp.pos hb hlog
  · rw [hU,val_add,val_max]
    norm_num
    exact tail_ratio hp.pos hb hlog

end
end Erdos708.Slim
