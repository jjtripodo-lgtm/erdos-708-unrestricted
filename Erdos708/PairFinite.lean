module
public import Erdos708.PairFold
public import Erdos708.PairRound

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Finset Erdos708.Double.Problem Erdos708.ProductClock
open scoped Classical
noncomputable section

variable {N p j z t : ℕ} {B : ℝ} {L : ℝ → ℝ}


theorem short_cost_bound (H : PrimeEstimates L B) (D : LogRules L)
    (hp : p.Prime) (h5 : 5 ≤ p) (h6 : p ≤ 600) (hw : p^2 < N) (hw' : N < p^3)
    (hj : (j:ℝ) ≤ 4*L N) (hj' : 4*L N < (j:ℝ)+1) (hj0 : 0 < j)
    (hs : 8*loLog p ≤ (j+1)*S) (hs' : (j+1)*S-8*loLog p ≤ 8*loLog p)
    (hl : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → val (loLog q) ≤ L q ∧ L q ≤ val (hiLog q)) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤ val (shortCost p j) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hN : 0 < L N := by
    have hjp : 0 < (j:ℝ) := by exact_mod_cast hj0
    linarith
  have hf := factor_round hj0 hj
  by_cases h : p < 41
  · rw [shortCost,ite_eq_left h]
    refine (H.small D h5 h hw hw'.le j hj'.le).trans ?_
    exact (mul_le_mul hf (small_fold h5 hl) (sum_nonneg (fun _ _ ↦ by positivity))
      (by positivity)).trans (sum_round hj0 _)
  rw [shortCost,ite_eq_right h]
  let z := 8*loLog p
  let t := (j+1)*S-z
  have hz : 0 < z := by
    have hn : 0 < (j+1)*S := Nat.mul_pos (Nat.succ_pos _) (by decide)
    unfold z
    omega
  have hS := S_pos
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast hz
  have hz1 : 0 < (z:ℝ)/(8*S) := by positivity
  have hx : (z:ℝ)/(8*S) ≤ L p := by
    have he : (z:ℝ)/(8*S) = val (loLog p) := by
      unfold val z
      push_cast
      field_simp
    rw [he]
    exact (hl p hp (by omega) h6).1
  have hL := D.pos _ hp1
  have hv : 1 ≤ L N/(2*L p) := by
    obtain ⟨y,hy,_,he⟩ := D.root_at hp.one_lt hw
    rw [le_div_iff₀ (by positivity : 0 < 2*L p)]
    linarith [D.mono (show 0 < (p:ℝ) by linarith) hy]
  have hex := exp_round (t := t) hj' hs rfl hz hx hN
  have hh : L (L N/(2*L p)) ≤ poly ((t:ℝ)/z) := by
    have hc := D.cubic (sub_nonneg.mpr hv)
    rw [show 1+(L N/(2*L p)-1) = L N/(2*L p) by ring] at hc
    exact hc.trans (poly_mono hex)
  have hnonneg : 0 ≤ L (L N/(2*L p)) := by
    have he := D.mul (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1)
    rw [mul_one] at he
    linarith only [he,D.mono (by norm_num : (0:ℝ)<1) hv]
  have hfrac : (3/2)/(L p)^2 ≤ (3/2)/((z:ℝ)/(8*S))^2 := by gcongr
  apply (H.mid D (by omega) hw).trans
  exact (mul_le_mul hf (add_le_add hh hfrac) (by positivity) (by positivity)).trans
    (cubic_round hj0 hz hs')


end
end Erdos708.Slim

