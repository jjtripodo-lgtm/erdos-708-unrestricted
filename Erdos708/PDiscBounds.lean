module
public import Erdos708.PDiscSmooth

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double.PDisc
open Finset
open scoped Classical
noncomputable section

variable (clr : ℕ → Bool) (bal : Paired clr) (c : Bool) {s p : ℕ}

include bal in
theorem disc (p : ℕ) (ep : Endpoint clr c p) (N : ℕ) (hN : 0 < N) (z : ℤ) :
    (src clr c p N).card ≤ (tgt clr c p z N).card + (sm clr c p N).card ∧
    (tgt clr c p z N).card + 1 ≤ (src clr c p N).card + (sm clr c p N).card := by
  induction p using Nat.strong_induction_on generalizing N z with
  | h p ih =>
    have hu := unit clr c p N hN
    rcases ep with rfl | ⟨hp,hc⟩
    · obtain ⟨hs,ht⟩ := cutoff_zero clr c N z
      omega
    obtain ⟨s,es,hs,hprev⟩ := previous clr c hp.pos
    obtain ⟨w,hl,hr⟩ := cut_tgt clr c hp hs N z
    have ha := cut_src clr c hp hs N
    rw [← next_src clr c hp hc hprev] at ha
    rw [← next_tgt clr c hp hc hprev] at hl hr
    rcases es with rfl | ⟨hsp,hsc⟩
    · obtain ⟨sa,ta⟩ := cutoff_zero clr c N z
      obtain ⟨sb,tb⟩ := cutoff_zero clr c (N/p) w
      omega
    obtain ⟨b,hb,hsb,hbp,_⟩ := bal s p hsp hp hs (hsc.trans hc.symm)
    have hres := reserve_step clr c hp hc hprev hb hsb hbp N
    obtain ⟨ha₁,ha₂⟩ := ih s hs (Or.inr ⟨hsp,hsc⟩) N hN z
    by_cases hk : N/p = 0
    · have hnp := (Nat.div_lt_iff_lt_mul hp.pos).mp (show N/p < 1 by omega)
      rw [one_mul] at hnp
      have he := small_eq clr c hnp.le
      rw [hk] at ha hl hr
      obtain ⟨h₁,h₂⟩ := no_elements clr c s w
      rw [he] at hres ⊢
      omega
    obtain ⟨hb₁,hb₂⟩ := ih s hs (Or.inr ⟨hsp,hsc⟩) (N/p) (Nat.pos_of_ne_zero hk) w
    omega

include bal in
lemma extra_bound (ep : Endpoint clr c s) (hp : p.Prime) (hs : s < p) (N : ℕ)
    (hN : 0 < N) (z : ℤ) :
    (A clr c s p N).card ≤ (B clr c s p z N).card +
      (sm clr c s N).card + (sm clr c s (max 1 (N/p))).card := by
  obtain ⟨w,hl,hr⟩ := cut_tgt clr c hp hs N z
  have ha := cut_src clr c hp hs N
  have h₁ := (disc clr bal c s ep N hN z).1
  by_cases hk : N/p = 0
  · rw [hk] at ha hr ⊢
    obtain ⟨h₃,h₄⟩ := no_elements clr c s w
    have h₅ := unit clr c s (max 1 0) (by decide)
    omega
  rw [max_eq_right (show 1 ≤ N/p from Nat.pos_of_ne_zero hk)]
  have h₂ := (disc clr bal c s ep (N/p) (Nat.pos_of_ne_zero hk) w).2
  omega

end
end Erdos708.Double.PDisc
