module
public import Erdos708.SlimBracket

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section

variable {a w T : ℝ} {j n e g u : ℕ} {q r : ℝ → ℝ}

private theorem cell_arithmetic (H : Bracket a)
    (hc : e*kh^3 < g*(table 108).lo*kh^2 + u*(table 108).lo^3) :
    val e ≤ a * val g + a^3 * val u := by
  let l := (table 108).lo
  have h : (e:ℝ)*kh^3 < g*(l:ℝ)*kh^2 + u*(l:ℝ)^3 := by exact_mod_cast hc
  have hS := S_pos
  have hk := kh_pos
  have hl : (l:ℝ)/kh ≤ a := H.lo
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hl (val_nonneg g))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 3) (val_nonneg u)))
  unfold val
  field_simp
  linarith only [h]

theorem boundary_cell (H : Bracket a) (D : Compact.Profiles q r correction T)
    (hw : 0 ≤ w) (hj : 4*w < (j:ℝ)+1)
    (ht : T ≤ time (w+1/5) a) (hn : n = bndIndex j)
    (k : ℕ) (hk : grid k = T)
    (g₀ : ℕ → ℕ) (hg : ∀ m, k ≤ m → m ≤ 3600 → (g₀ m : ℝ) ≤ S*q (grid m))
    (hc : (if n < k then true else
      decide (n ≤ 3600 ∧ e*kh^3 < g₀ n*(table 108).lo*kh^2 + hd n*(table 108).lo^3))
      = true) :
    val e ≤ charge q correction (w+1/5) a := by
  have h₁ : time (w+1/5) a ≤ grid n := hn.symm ▸ H.index hw hj
  have h₂ := ht.trans h₁
  have h₃ : k ≤ n := by
    rw [←hk,grid,grid] at h₂
    exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<400)).mp h₂
  rw [ite_eq_right (not_lt_of_ge h₃),decide_eq_true_eq] at hc
  have h₄ : val (g₀ n) ≤ q (grid n) :=
    (div_le_iff₀ S_pos).mpr ((hg _ h₃ hc.1).trans_eq (mul_comm _ _))
  have h₅ : val (hd n) ≤ correction (grid n) :=
    (div_le_iff₀ S_pos).mpr ((h_grid _).1.trans_eq (mul_comm _ _))
  have ha : 0 ≤ a := by linarith only [H.low]
  exact (cell_arithmetic H hc.2).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h₄.trans (D.g_mono _ _ ht h₁)) ha)
    (mul_le_mul_of_nonneg_left (h₅.trans (correction_mono h₁)) (pow_nonneg ha _)))

theorem lower_cell (H : Bracket a) (D : Compact.Profiles q r correction 2)
    (Gd : GridBounds q r) (hw : 0 ≤ w) (hj : 4*w < (j:ℝ)+1) (hj' : j < 192)
    (ht : 2 ≤ time (w+1/5) a) :
    val ((table 108).F j) ≤ charge q correction (w+1/5) a := by
  have h := clockBoundary_pass
  simp only [clockBoundary,Bool.and_eq_true] at h
  have hc := span_at h.1.1.1.2 j (Nat.zero_le _) hj'
  simp only [bndCell,Bool.false_eq_true,ite_false] at hc
  exact boundary_cell (n := bndIndex j) H D hw hj ht rfl 800 (by norm_num [grid]) D0
    (fun m _ hm ↦ (Gd.minus _ hm).1) hc

theorem upper_cell (H : Bracket a) (D : Compact.Profiles r q correction (19/20))
    (Gd : GridBounds q r) (hw : 0 ≤ w) (hj : 4*w < (j:ℝ)+1) (hj' : j < 192)
    (ht : 19/20 ≤ time (w+1/5) a) :
    val ((table 108).U j) ≤ charge r correction (w+1/5) a := by
  have h := clockBoundary_pass
  simp only [clockBoundary,Bool.and_eq_true] at h
  have hc := span_at h.1.1.2 j (Nat.zero_le _) hj'
  simp only [bndCell,ite_true] at hc
  exact boundary_cell (n := bndIndex j) H D hw hj ht rfl 380 (by norm_num [grid]) A0
    (fun m hm hn ↦ (Gd.plus m hm hn).1) hc

end
end Erdos708.Slim
