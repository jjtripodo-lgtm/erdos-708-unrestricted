module
public import Erdos708.MertensRows

@[expose] public section

set_option warningAsError true
namespace Erdos708.Mertens
open Finset FloorKernels
open scoped Classical
noncomputable section

def weight (z c : ℝ) (n : ℕ) := min c (Real.log z - Real.log n)
def tent (P : Finset ℕ) (z c : ℝ) := ∑ n ∈ cells P z, weight z c n * (n:ℝ)⁻¹

variable {P : Finset ℕ} {p n : ℕ} {x y z c : ℝ}

theorem shift_cost (hq : Nat.Prime p) (hz : 0 < z) (P : Finset ℕ) (c : ℝ) :
    tent P z c - Real.log p * H P z ≤
      ∑ n ∈ cells P (z/p), weight z c (p*n) * (n:ℝ)⁻¹ := by
  let f := fun n : ℕ => (weight z c n - Real.log p) * (n:ℝ)⁻¹
  have hp : (0:ℝ) < p := zero_lt_one.trans (p_pos hq)
  have hm := cells_mono (P:=P) (show 0 ≤ z/p by positivity)
    (div_le_self hz.le (p_pos hq).le)
  have hs : (∑ n ∈ cells P z, f n) ≤ ∑ n ∈ cells P (z/p), f n := by
    have h : (∑ n ∈ cells P (z/p), -f n) ≤ ∑ n ∈ cells P z, -f n := by
      apply sum_le_sum_of_subset_of_nonneg hm
      intro n hn hn'
      obtain ⟨hn0,_,hF⟩ := (mem_cells hz.le).mp hn
      have hl : z/p < (n:ℝ) := by
        by_contra! ht
        exact hn' ((mem_cells (by positivity)).mpr ⟨hn0,ht,hF⟩)
      have hlog := Real.log_le_log (by positivity : 0 < z/p) hl.le
      rw [Real.log_div hz.ne' hp.ne'] at hlog
      apply neg_nonneg.mpr
      apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
      linarith [show weight z c n ≤ Real.log z - Real.log n from min_le_right _ _]
    simpa only [sum_neg_distrib,neg_le_neg_iff] using h
  have he : tent P z c - Real.log p * H P z = ∑ n ∈ cells P z, f n := by
    rw [tent,H,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => (sub_mul _ _ _).symm)
  rw [he]
  apply hs.trans
  apply sum_le_sum
  intro n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast ((mem_cells (by positivity)).mp hn).1
  unfold f
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold weight
  rw [Nat.cast_mul,Real.log_mul hp.ne' hn0.ne']
  apply le_min
  · exact (sub_le_self _ (Real.log_nonneg (p_pos hq).le)).trans (min_le_left _ _)
  · linarith [min_le_right c (Real.log z - Real.log n)]

theorem tent_step (hp : IsList P) (hq : Nat.Prime p) (hn : p ∉ P) (hz : 0 < z) (c : ℝ) :
    tent (insert p P) z c ≤ (1-(p:ℝ)⁻¹)*tent P z c +
      (p:ℝ)⁻¹*Real.log p * H P z := by
  have h := mul_le_mul_of_nonneg_left (shift_cost hq hz P c)
    (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)
  have he : tent P z c = tent (insert p P) z c +
      (p:ℝ)⁻¹ * (∑ n ∈ cells P (z/p), weight z c (p*n) * (n:ℝ)⁻¹) := by
    rw [tent,weighted_strip hp hq hn hz.le,tent,mul_sum]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [Nat.cast_mul,mul_inv]
    ring
  linarith

theorem charge_pos (hp : IsList P) : 0 ≤ charge P := by
  apply sum_nonneg
  intro p h
  exact div_nonneg (Real.log_nonneg (p_pos (hp p h)).le) (sub_nonneg.mpr (p_pos (hp p h)).le)

theorem tent_control (hp : IsList P) (hz : 0 < z) (c : ℝ) :
    tent P z c ≤ density P * tent ∅ z c + charge P * H P z := by
  induction P using Finset.induction_on with
  | empty => simp [density,charge]
  | @insert p P hn ih =>
    have hq := hp p (mem_insert_self _ _)
    have hl : IsList P := fun _ h => hp _ (mem_insert_of_mem h)
    have hx := p_pos hq
    have hf := factor_pos hq
    have h1 := mul_le_mul_of_nonneg_left (ih hl) hf
    have h2 := mul_le_mul_of_nonneg_left (H_step hl hq hn hz.le) (charge_pos hp)
    have he : Real.log p/((p:ℝ)-1) * (1-(p:ℝ)⁻¹) = (p:ℝ)⁻¹*Real.log p := by
      have hpn : (p:ℝ) ≠ 0 := by linarith
      have hpn' : (p:ℝ)-1 ≠ 0 := by linarith
      field_simp
    have h3 : charge (insert p P) = Real.log p/((p:ℝ)-1) + charge P := sum_insert hn
    have h4 : density (insert p P) = (1-(p:ℝ)⁻¹)*density P := prod_insert hn
    rw [h3] at h2
    rw [h4,h3]
    linarith [tent_step hl hq hn hz c,congrArg (fun v => v*H P z) he]

theorem tent_low (hx : 0 < x) (hxz : x ≤ z) (hc : 0 ≤ c)
    (hle : c ≤ Real.log z - Real.log x) (P : Finset ℕ) :
    c * H P x ≤ tent P z c := by
  have hz := hx.trans_le hxz
  have h : c * H P x = ∑ n ∈ cells P x, weight z c n * (n:ℝ)⁻¹ := by
    rw [H,mul_sum]
    apply sum_congr rfl
    intro n hn
    obtain ⟨hn0,hn',_⟩ := (mem_cells hx.le).mp hn
    have hlog := Real.log_le_log (by exact_mod_cast hn0 : (0:ℝ)<n) hn'
    rw [weight,min_eq_left (by linarith : c ≤ Real.log z-Real.log n)]
  rw [h]
  apply sum_le_sum_of_subset_of_nonneg (cells_mono hx.le hxz)
  intro n hn _
  obtain ⟨hn0,hn',_⟩ := (mem_cells hz.le).mp hn
  exact mul_nonneg (le_min hc (sub_nonneg.mpr (Real.log_le_log
    (by exact_mod_cast hn0 : (0:ℝ)<n) hn'))) (by positivity)

theorem tent_high (P : Finset ℕ) (z c : ℝ) : tent P z c ≤ c * H P z := by
  rw [H,mul_sum]
  exact sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))

theorem transfer (hp : IsList P) (hx : 0 < x) (hxz : x ≤ z) (hc : 0 ≤ c)
    (hle : c ≤ Real.log z - Real.log x) :
    c * H P x ≤ density P * (c * H ∅ z) + charge P * H P z := by
  exact ((tent_low hx hxz hc hle P).trans (tent_control hp (hx.trans_le hxz) c)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (tent_high ∅ z c) (density_range hp).1) _)

end
end Erdos708.Mertens
