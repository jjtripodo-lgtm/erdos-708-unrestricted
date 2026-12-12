module
public import Erdos708.PDiscBounds

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double.PDisc
open Finset
open scoped Classical
noncomputable section

lemma tiny_cut (clr : ℕ → Bool) (bal : Paired clr) (c : Bool) {s t p N : ℕ} (z : ℤ)
    (ep : Endpoint clr c s) (hs : s < t) (ht : t = 1 ∨ t.Prime) (hp : t < p) (hpp : p.Prime) :
    ((A clr c s p N).filter fun n => ¬tiny t n).card ≤ (B clr c s p z N).card := by
  by_cases hN : N ≤ t
  · have hem : ((A clr c s p N).filter fun n => ¬tiny t n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      simp only [A, src, mem_filter, mem_Icc] at hn
      exact hn.2 (fun _ _ hd => (Nat.le_of_dvd hn.1.1.1.1 hd).trans (hn.1.1.1.2.trans hN))
    simp [hem]
  have sum := card_filter_add_card_filter_not (s := A clr c s p N) (tiny t)
  rcases ht with rfl | ht
  · have he : s = 0 := by omega
    subst s
    have h1 : 1 ≤ ((A clr c 0 p N).filter (tiny 1)).card := by
      apply card_pos.mpr
      refine ⟨1,?_⟩
      simp only [A, src, mem_filter, mem_Icc]
      exact ⟨⟨⟨⟨le_rfl,by omega⟩, fun q hq _ _ => hq.not_dvd_one⟩,
        hpp.not_dvd_one⟩, fun q hq hd => (hq.not_dvd_one hd).elim⟩
    have ha := cut_src clr c hpp (show 0 < p by omega) N
    obtain ⟨w,_,hr⟩ := cut_tgt clr c hpp (show 0 < p by omega) N z
    obtain ⟨ha₁,hb₁⟩ := cutoff_zero clr c N z
    obtain ⟨ha₂,hb₂⟩ := cutoff_zero clr c (N/p) w
    omega
  have bound := extra_bound clr bal c ep hpp (lt_trans hs hp) N (by omega) z
  have hNK : t * max 1 (N/p) ≤ N := by
    rcases le_total 1 (N/p) with h | h
    · rw [max_eq_right h]
      exact (Nat.mul_le_mul_right (N/p) hp.le).trans (Nat.mul_div_le N p)
    rw [max_eq_left h, Nat.mul_one]
    omega
  have hres := reserve clr c hpp ht hs le_rfl hp hNK
  omega

/-- An alternating color filter below t, plus exact depth at any prime p above t.
The source pays for rounding by omitting the cofactors with no prime larger than t. -/
theorem «exact» (clr : ℕ → Bool) (bal : Paired clr) (c : Bool) (t p N : ℕ) (z : ℤ)
    (ht : t = 1 ∨ (t.Prime ∧ clr t = c)) (hp : t < p) (hpp : p.Prime) :
    ((Finset.Icc 1 N).filter (fun n : ℕ ↦ (∀ q : ℕ, q.Prime → clr q = c → q < t → ¬ q ∣ n) ∧ ¬ p ∣ n ∧ ∃ r : ℕ, r.Prime ∧ t < r ∧ r ∣ n)).card ≤
    ((Finset.Ico z (z+(N:ℤ))).filter (fun x : ℤ ↦ (∀ q : ℕ, q.Prime → clr q = c → q < t → ¬ (q:ℤ) ∣ x) ∧ ¬ (p:ℤ) ∣ x)).card := by
  have htp : 0 < t := ht.elim (fun h => by omega) (fun h => h.1.pos)
  obtain ⟨s,ep,hs,hprev⟩ := previous clr c htp
  refine le_trans (card_le_card ?_) ((tiny_cut clr bal c (N := N) z ep hs
    (ht.imp_right And.left) hp hpp).trans (card_le_card ?_))
  · intro n hn
    simp only [A, src, mem_filter] at hn ⊢
    obtain ⟨hn,hq,hnp,r,hr,htr,hd⟩ := hn
    exact ⟨⟨⟨hn,fun q hq' hc hqs => hq q hq' hc ((hprev q hq' hc).mpr hqs)⟩, hnp⟩,
      fun h => htr.not_ge (h r hr hd)⟩
  intro x hx
  simp only [B, tgt, mem_filter] at hx ⊢
  obtain ⟨⟨hx,hq⟩,hxp⟩ := hx
  exact ⟨hx, fun q hq' hc hqt => hq q hq' hc ((hprev q hq' hc).mp hqt), hxp⟩

end
end Erdos708.Double.PDisc
