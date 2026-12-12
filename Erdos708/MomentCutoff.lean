module
public import Erdos708.MomentCompare
public import Erdos708.MomentSeed
public import Erdos708.EPFinite
public import Erdos708.EPLong

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim Erdos708.Double.Problem Erdos708.Elementary
noncomputable section
variable {L : ℝ → ℝ} {E : ℕ → ℝ} {κ : ℝ} {x : Grid} {N p : ℕ} {g f : ℝ → ℝ}
theorem grid_long (D : LogRules L) (I : Counts L E)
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
  apply signed_gap hN z hl (I.long D h3 hw)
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

theorem grid_short (D : LogRules L) (I : Counts L E)
    (X : Interpreted L x) (hp : x.p.Prime) (h3 : 3 ≤ x.p) (h6 : x.p ≤ 600)
    (HL : TableLogs L) (g : altGrid x = true)
    (hw : x.p^2 < N) (hw' : N < x.p^3) (z : ℤ) :
    (twoLarge x.p N).card ≤ (survivors x.p N z).card := by
  apply le_trans (Finset.card_le_card (short_subset hw'.le))
  rcases eq_or_ne x.p 3 with he|he
  · rw [he] at hw' ⊢
    rw [no_pair_three hw'.le,Finset.card_empty]
    exact Nat.zero_le _
  have h5 : 5 ≤ x.p := by
    have hn : x.p ≠ 4 := by intro he'; rw [he'] at hp; exact (by decide : ¬Nat.Prime 4) hp
    omega
  have hp1 : (1:ℝ)<x.p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<x.p := by linarith
  have hN : 0 < N := by omega
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hl := D.mono (show (0:ℝ)<(x.p:ℝ)^2 by positivity)
    (by exact_mod_cast hw.le : (x.p:ℝ)^2 ≤ N)
  rw [sq,D.mul hp0 hp0] at hl
  have hu : L N < 3*L x.p := by
    rw [← D.cube hp0,←not_le,D.compare (by positivity) hN']
    exact not_le_of_gt (by exact_mod_cast hw')
  have hL : 0 < L N := by linarith [D.pos _ hp1]
  obtain ⟨hlp,hup⟩ := HL _ hp h3 h6
  let j := ⌊4*L N⌋₊
  have hj : (j:ℝ) ≤ 4*L N := Nat.floor_le (by positivity)
  have hj' : 4*L N < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hja : 8*loLog x.p / S ≤ j := by
    apply floor_lower _ hj'
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    unfold val at hlp
    linarith
  have hjb : j < up (12*hiLog x.p) S := by
    apply upper_jump _ hj
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    unfold val at hup
    linarith
  simp only [altGrid,ite_eq_right he,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨ha,_,hb⟩,hc⟩ := g
  obtain ⟨hf,hs,hs',hu'⟩ := of_decide_eq_true (span_at hc _ hja hjb)
  have hcost := I.alt_cost_bound D hp h5 h6 hw hw' hj hj' (ha.trans_le hja) hs hs' HL
  apply signed_gain hN z hL hcost
  apply le_trans (short_round hf hu')
  have h₀ := (X.env.cells j (hjb.le.trans hb) z N hN' (by simpa using hj)).1
  exact mul_le_mul (by linarith only [hj]) (sub_le_sub X.lo h₀)
    (sub_nonneg.mpr (val_mono hf)) hL.le

theorem small_cutoff (D : LogRules L) (I : Counts L E) (HL : TableLogs L)
    (hp : p.Prime) (h6 : p ≤ 600) (hw : p^2 < N) (z : ℤ) :
    (twoLarge p N).card ≤ (survivors p N z).card := by
  rcases hp.two_le.eq_or_lt with he|h3
  · subst p; exact two_survivors N z
  obtain ⟨i,hi,he⟩ := table_cover hp h3 h6
  subst p
  have X := interpreted_table D HL (show i+1 ≤ 108 by omega)
  have hg := gridStep_pass i (Nat.zero_le _) hi
  simp only [gridStep,Bool.and_eq_true] at hg
  rcases lt_or_ge N ((table (i+1)).p^3) with h|h
  · exact grid_short D I X hp h3 h6 HL (altGrid_pass hi) hw h z
  · exact grid_long D I X h3 (HL _ hp h3 h6).1 hg.1.2 h z


theorem large_cutoff (S : LogRules L) (I : Counts L E)
    (D : Delay g f) (term : Terminal g f correction κ)
    {K e : ℝ} (hk : 0 ≤ K) (hκ : 0 < κ)
    (r : Endpoint (density p/κ) (L p) e) (he' : e ≤ E p)
    (B : CorrectBound g f (fun T ↦ L T + 1/2) K (density p/κ) (error (density p) p))
    (hp : p.Prime) (hg : 600 < p) (hw : p^2 < N) (z : ℤ) :
    (twoLarge p N).card ≤ (survivors p N z).card := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlp : (p:ℝ)^2 ≤ N := by exact_mod_cast hw.le
  have hv : 2*L p ≤ L N := by
    have hm := S.mono (by positivity) hlp
    rw [sq,S.mul hp0 hp0] at hm
    linarith
  have hl : 0 < L N := by linarith [r.large]
  have he := error_int hκ p N 1
  rw [Int.cast_one] at he
  apply Nat.cast_le (α := ℝ) |>.mp
  refine B.compare D term r hk hN hv rfl (error_int hκ _ _ z) he ?_ ?_
  · intro hq
    have hc : N ≤ p^3 := by
      rw [← S.cube hp0,S.compare hN (by positivity)] at hq
      exact_mod_cast hq
    have hlp' : 0 < L p := by linarith only [r.large]
    apply le_trans _ ((I.cubic S (by omega : 41 ≤ p) hw hc).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right
        (div_le_div_of_nonneg_right (sub_le_sub_left he' _) hlp'.le) _) (by norm_num)))
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (short_subset hc))) hN.le) hl.le
  · intro hq
    have hc : p^3 ≤ N := by
      rw [← S.cube hp0,S.compare (by positivity) hN] at hq
      exact_mod_cast hq
    apply (I.long S (by omega : 3 ≤ p) hc).trans
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply div_le_div_of_nonneg_right _ hN.le
    apply le_sub_iff_add_le.mpr
    rw [add_comm,←Nat.cast_add]
    exact Nat.cast_le.mpr (positive_supply p N)



end
end Erdos708.ProductClock.Moment
