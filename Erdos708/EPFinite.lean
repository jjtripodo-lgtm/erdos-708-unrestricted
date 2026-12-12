module
public import Erdos708.SlimAlt
public import Erdos708.PairFold
public import Erdos708.PairRound
public import Erdos708.EPPair

@[expose] public section

set_option warningAsError true
namespace Erdos708.Elementary
open Erdos708.Double.Problem Erdos708.ProductClock Erdos708.ProductClock.Recip
open scoped Classical
noncomputable section

variable {p n N : ℕ} {x y : ℝ} {L : ℝ → ℝ} {E : ℕ → ℝ}


open Erdos708.Slim
variable {j z t : ℕ}

theorem alt_sum (r : ℕ) : 26/10*val r ≤ val (up (13*r) 5) := by
  apply le_trans _ (val_up _ (by decide : 0 < 5))
  unfold val
  push_cast
  exact le_of_eq (by ring)

theorem alt_round (hz : 0 < z) (ht : t ≤ z) :
    26/10*(poly ((t:ℝ)/z)+(22/100)/((z:ℝ)/(8*S))) ≤
      val (up (13*(50*t*(6*z*z-3*t*z+2*t*t)+11*8*6*S*z*z)*S) (5*50*6*z^3)) := by
  apply le_trans _ (val_up _ (by positivity : 0 < 5*50*6*z^3))
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast hz
  have hS := S_pos
  have hs : 3*t*z ≤ 6*z*z := by gcongr;omega
  unfold val poly
  push_cast [Nat.cast_sub hs]
  exact le_of_eq (by field_simp; ring)

namespace Counts
variable (H : Counts L E) (D : LogRules L)
include H D

theorem cubicWeak (h41 : 41 ≤ p) (hw : p^2 < N) (hw' : N ≤ p^3) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤ 26/10*
      ((L N/L p-2)/2-(L N/L p-2)^2/12 + (22/100)/L p) := by
  apply (H.cubic D h41 hw hw').trans
  have hL := D.pos (p:ℝ) (by exact_mod_cast (show 1 < p by omega))
  have hu : 11/100-E p ≤ 22/100 := by linarith [(abs_le.mp (H.bound p h41)).1]
  gcongr

theorem alt_cost_bound
    (hp : p.Prime) (h5 : 5 ≤ p) (h6 : p ≤ 600) (hw : p^2 < N) (hw' : N < p^3)
    (hj : (j:ℝ) ≤ 4*L N) (hj' : 4*L N < (j:ℝ)+1) (hj0 : 0 < j)
    (hs : 8*loLog p ≤ (j+1)*S) (hs' : (j+1)*S-8*loLog p ≤ 8*loLog p)
    (hl : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → val (loLog q) ≤ L q ∧ L q ≤ val (hiLog q)) :
    L N * ((pairProducts p N).card / (N:ℝ)) ≤ val (altCost p j) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hN : 0 < L N := by
    have hjp : 0 < (j:ℝ) := by exact_mod_cast hj0
    linarith
  by_cases h : p < 41
  · rw [altCost,ite_eq_left h]
    refine (H.small D h5 h hw hw'.le j hj'.le).trans ?_
    exact (mul_le_mul_of_nonneg_left (small_fold h5 hl) (by norm_num : (0:ℝ) ≤ 26/10)).trans
      (alt_sum _)
  rw [altCost,ite_eq_right h]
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

  have hfrac : (22/100)/(L p) ≤ (22/100)/((z:ℝ)/(8*S)) := by gcongr
  apply (H.mid D (by omega) hw).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add hh hfrac) (by norm_num : (0:ℝ) ≤ 26/10)).trans
    (alt_round hz hs')


end Counts

end
end Erdos708.Elementary

