module
public import Erdos708.SlimGap
public import Erdos708.SlimTableLink
public import Erdos708.PairFinite

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock Erdos708.Double.Problem
noncomputable section

variable {L : ℝ → ℝ} {x : Grid} {N p j : ℕ} {z : ℤ}

theorem short_round {r f s j : ℕ} (hf : f ≤ r) (hs : s < j*(r-f)/4) :
    val s ≤ (j:ℝ)/4 * (val r - val f) := by
  apply le_trans (val_mono hs.le)
  apply le_trans (val_floor _ (show 0 < 4 by decide))
  rw [Nat.cast_ofNat,mul_comm j,val_mul]
  unfold val
  rw [Nat.cast_sub hf]
  apply le_of_eq
  ring

theorem table_short (D : LogRules L) {B : ℝ} (H : PrimeEstimates L B)
    (X : Interpreted L x) (hp : x.p.Prime) (h3 : 3 ≤ x.p) (h6 : x.p ≤ 600)
    (HL : TableLogs L) (g : shortGrid x = true)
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
  simp only [shortGrid,ite_eq_right he,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨ha,_,hb⟩,hc⟩ := g
  obtain ⟨hf,hs,hs',hu'⟩ := of_decide_eq_true (span_at hc _ hja hjb)
  have hcost := short_cost_bound H D hp h5 h6 hw hw' hj hj' (ha.trans_le hja) hs hs' HL
  apply signed_gain hN z hL hcost
  apply le_trans (short_round hf hu')
  have h₀ := (X.env.cells j (hjb.le.trans hb) z N hN' (by simpa using hj)).1
  exact mul_le_mul (by linarith only [hj]) (sub_le_sub X.lo h₀)
    (sub_nonneg.mpr (val_mono hf)) hL.le

theorem small_cutoff (D : LogRules L) {B : ℝ} (H : PrimeEstimates L B) (HL : TableLogs L)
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
  · exact table_short D H X hp h3 h6 HL hg.1.1.2 hw h z
  · exact table_long D H X h3 (HL _ hp h3 h6).1 hg.1.2 h z

end
end Erdos708.Slim
