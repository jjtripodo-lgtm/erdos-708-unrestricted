module
public import Erdos708.SlimTransition
public import Erdos708.PairCost

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock Erdos708.Double.Problem
noncomputable section

variable {L : ℝ → ℝ} {x : Grid} {N p j : ℕ} {z : ℤ} {w : ℝ}

theorem floor_lower {a b : ℕ} (ha : (a:ℝ)/S ≤ w) (hb : w < (b:ℝ)+1) :
    a / S ≤ b := by
  have h0 : 0 < S := by decide
  have h1 := (div_lt_iff₀ S_pos).mp (ha.trans_lt hb)
  have h2 : a < (b+1)*S := by exact_mod_cast h1
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h0).mpr h2)

theorem upper_jump {a b : ℕ} (ha : w < (a:ℝ)/S) (hb : (b:ℝ) ≤ w) :
    b < up a S := by
  exact_mod_cast (hb.trans_lt ha).trans_le (up_ge a (show 0 < S by decide))

theorem signed_gain (hN : 0 < N) (t : ℤ) (hw : 0 < w) {C : ℝ}
    (hshort : w * ((pairProducts p N).card / (N:ℝ)) ≤ C)
    (hcert : C ≤ w*(density p-error (density p) p t N)) :
    (pairProducts p N).card ≤ (survivors p N t).card := by
  have hc := hshort.trans hcert
  unfold error at hc
  rw [count_int,sub_sub_cancel] at hc
  exact Nat.cast_le (α := ℝ) |>.mp
    ((div_le_div_iff_of_pos_right (by exact_mod_cast hN : (0:ℝ)<N)).mp
      (le_of_mul_le_mul_left hc hw))

theorem signed_gap (hN : 0 < N) (t : ℤ) (hw : 0 < w)
    (hpr : 63/100 ≤ w*((largePrimes p N).card / (N:ℝ)))
    (hcert : w*(error (density p) p t N + -error (density p) p 1 N) ≤ 3/5) :
    (twoLarge p N).card ≤ (survivors p N t).card := by
  have hc := hcert.trans ((show (3:ℝ)/5 ≤ 63/100 by norm_num).trans hpr)
  unfold error at hc
  rw [count_int,←Int.cast_one (R:=ℝ),count_int,neg_sub,
    show ∀ a b c : ℝ, a - b + (c-a) = c-b by intros;ring,←sub_div] at hc
  have hnat : (survivors p N 1).card ≤ (survivors p N t).card + (largePrimes p N).card := by
    have h := (div_le_div_iff_of_pos_right (by exact_mod_cast hN : (0:ℝ)<N)).mp
      (le_of_mul_le_mul_left hc hw)
    rw [sub_le_iff_le_add,add_comm] at h
    exact_mod_cast h
  exact Nat.le_of_add_le_add_right ((positive_supply p N).trans hnat)

theorem table_cell_bound (X : Interpreted L x) (hj : j ≤ 192)
    (h₀ : (j:ℝ) ≤ 4*L N) (h₁ : 4*L N < (j:ℝ)+1) (hN : 0 < N)
    (h : 5*(j+1)*(x.F j+x.U j) < 12*S) :
    L N * (error (density x.p) x.p z N + -error (density x.p) x.p 1 N) ≤ 3/5 := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hl : 0 ≤ L N := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h₀' : (j:ℝ) ≤ (↑(4:ℕ):ℝ)*L N := by simpa using h₀
  have hA := (X.env.cells j hj z N hN' h₀').1
  have hB := (X.env.cells j hj 1 N hN' h₀').2
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hA hB) hl)
  rw [←val_add]
  have hcap : (5:ℝ)*(j+1)*↑(x.F j+x.U j:ℕ) < 12*S := by exact_mod_cast h
  have hs : L N ≤ ((j:ℝ)+1)/4 := by linarith
  apply le_trans (mul_le_mul_of_nonneg_right hs (val_nonneg _))
  unfold val
  rw [←mul_div_assoc]
  apply (div_le_iff₀ S_pos).mpr
  linarith only [hcap]

theorem table_tail_bound (X : Interpreted L x) (hw : 192 ≤ 4*L N) (hN : 0 < N)
    (h : 5*48*(x.F8+x.U8) < 3*S) :
    L N * (error (density x.p) x.p z N + -error (density x.p) x.p 1 N) ≤ 3/5 := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hw' : (↑(192:ℕ):ℝ) ≤ (↑(4:ℕ):ℝ)*L N := by simpa using hw
  have hA := (X.env.tail z N hN' hw').1
  have hB := (X.env.tail 1 N hN' hw').2
  have hC := add_le_add hA hB
  rw [←add_mul,←val_add] at hC
  norm_num only [Nat.cast_ofNat] at hC
  have hcap : (5:ℝ)*48*↑(x.F8+x.U8:ℕ) < 3*S := by exact_mod_cast h
  have hb : 48*val (x.F8+x.U8) ≤ 3/5 := by
    unfold val
    rw [←mul_div_assoc]
    apply (div_le_iff₀ S_pos).mpr
    linarith only [hcap]
  let d := error (density x.p) x.p z N + -error (density x.p) x.p 1 N
  change L N * d ≤ 3/5
  by_cases hd : d ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ L N) hd).trans (by norm_num)
  have hr : 1 ≤ 4*L N/192 := by linarith
  have hr' : L N ≤ 48*(4*L N/192)^8 := by
    have h' := pow_le_pow_right₀ hr (show 1 ≤ (8:ℕ) by decide)
    rw [pow_one] at h'
    linarith only [h']
  apply le_trans (mul_le_mul_of_nonneg_right hr' (le_of_not_ge hd))
  rw [mul_assoc,mul_comm _ d]
  exact (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 48)).trans hb

theorem table_long (D : LogRules L) {B : ℝ} (H : PrimeEstimates L B)
    (X : Interpreted L x) (h3 : 3 ≤ x.p) (hlog : val (loLog x.p) ≤ L x.p)
    (g : longGrid x = true) (hw : x.p^3 ≤ N) (z : ℤ) :
    (twoLarge x.p N).card ≤ (survivors x.p N z).card := by
  simp only [longGrid,Bool.and_eq_true,decide_eq_true_eq] at g
  have hp : 1 < (x.p:ℝ) := by exact_mod_cast (show 1 < x.p by omega)
  have hlow : 3 * L x.p ≤ L N := by
    rw [← D.cube (by linarith)]
    exact D.mono (by positivity) (by exact_mod_cast hw)
  have hl : 0 < L N := by linarith [D.pos _ hp]
  have hN : 0 < N := lt_of_lt_of_le (pow_pos (by omega) 3) hw
  apply signed_gap hN z hl (H.long D h3 hw)
  rcases le_or_gt 192 (4*L N) with h|h
  · exact table_tail_bound X h hN g.1
  let j := ⌊4*L N⌋₊
  have hl' : (j:ℝ) ≤ 4*L N := Nat.floor_le (by positivity)
  have hu' : 4*L N < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < 192 := by exact_mod_cast hl'.trans_lt h
  have hb : 12*loLog x.p / S ≤ j := by
    apply floor_lower _ hu'
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    unfold val at hlog
    linarith only [hlog,hlow]
  exact table_cell_bound X hj.le hl' hu' hN
    (of_decide_eq_true (span_at g.2 j hb (by omega)))

end
end Erdos708.Slim
