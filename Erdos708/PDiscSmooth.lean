module
public import Erdos708.PDiscGrid

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double.PDisc
open Finset
open scoped Classical
noncomputable section

variable (clr : ℕ → Bool) (c : Bool) {s p t b : ℕ}

def Endpoint (s : ℕ) := s = 0 ∨ (s.Prime ∧ clr s = c)
def Prev (s t : ℕ) := ∀ q : ℕ, q.Prime → clr q = c → (q < t ↔ q ≤ s)

lemma previous (ht : 0 < t) :
    ∃ s, Endpoint clr c s ∧ s < t ∧ Prev clr c s t := by
  let F := (range t).filter fun q => q.Prime ∧ clr q = c
  by_cases h : F.Nonempty
  · have hm := max'_mem F h
    simp only [F, mem_filter, mem_range] at hm
    refine ⟨F.max' h, Or.inr hm.2, hm.1, ?_⟩
    intro q hq hc
    exact ⟨fun hqt => le_max' F q (mem_filter.mpr ⟨mem_range.mpr hqt, hq, hc⟩),
      fun hqs => lt_of_le_of_lt hqs hm.1⟩
  refine ⟨0, Or.inl rfl, ht, ?_⟩
  intro q hq hc
  have := hq.pos
  constructor
  · intro hqt
    exact False.elim (h ⟨q,mem_filter.mpr ⟨mem_range.mpr hqt,hq,hc⟩⟩)
  omega

lemma next_av (hp : p.Prime) (hc : clr p = c) (hprev : Prev clr c s p) (n : ℕ) :
    av clr c p n ↔ av clr c s n ∧ ¬p ∣ n := by
  constructor
  · intro h
    exact ⟨fun q hq hcol hqs => h q hq hcol ((hprev q hq hcol).mpr hqs).le, h p hp hc le_rfl⟩
  rintro ⟨h,hn⟩ q hq hcol hqp
  rcases hqp.eq_or_lt with rfl | hlt
  · exact hn
  exact h q hq hcol ((hprev q hq hcol).mp hlt)

lemma next_src (hp : p.Prime) (hc : clr p = c) (hprev : Prev clr c s p) (N : ℕ) :
    src clr c p N = A clr c s p N := by
  ext n
  simp only [src, A, mem_filter, next_av clr c hp hc hprev, and_assoc]

lemma next_tgt (hp : p.Prime) (hc : clr p = c) (hprev : Prev clr c s p) (N : ℕ) (z : ℤ) :
    tgt clr c p z N = B clr c s p z N := by
  have h (a : ℕ) (x : ℤ) : az clr c a x ↔ av clr c a x.natAbs := by
    simp only [az, av, Int.natCast_dvd]
  ext n
  simp only [tgt, B, mem_filter, h, next_av clr c hp hc hprev, and_assoc, Int.natCast_dvd]

lemma unit (s N : ℕ) (h : 0 < N) : 1 ≤ (sm clr c s N).card := by
  apply card_pos.mpr
  refine ⟨1, ?_⟩
  simp only [sm, src, mem_filter, mem_Icc]
  exact ⟨⟨⟨le_rfl,h⟩, fun q hq _ _ => hq.not_dvd_one⟩, fun q hq hd => (hq.not_dvd_one hd).elim⟩

lemma cutoff_zero (N : ℕ) (z : ℤ) :
    (src clr c 0 N).card = N ∧ (tgt clr c 0 z N).card = N := by
  have h (n : ℕ) : av clr c 0 n := fun q hq _ hq0 => (hq.pos.not_ge hq0).elim
  have g (x : ℤ) : az clr c 0 x := fun q hq _ hq0 => (hq.pos.not_ge hq0).elim
  simp [src, tgt, h, g, Nat.card_Icc, Int.card_Ico]

lemma reserve (hp : p.Prime) (hb : b.Prime) (hsb : s < b) (hbt : b ≤ t) (htp : t < p)
    {N K : ℕ} (hNK : b*K ≤ N) :
    (sm clr c s N).card + (sm clr c s K).card ≤
      ((A clr c s p N).filter (tiny t)).card := by
  let S := sm clr c s N
  let T := sm clr c s K
  let f : ℕ → ℕ := fun n => b*n
  have inj : Function.Injective f := fun _ _ he => Nat.mul_left_cancel hb.pos he
  have disj : Disjoint S (T.image f) := by
    apply disjoint_left.mpr
    intro n hn h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact hsb.not_ge ((mem_filter.mp hn).2 b hb (dvd_mul_right _ _))
  have subset : S ∪ T.image f ⊆ (A clr c s p N).filter (tiny t) := by
    intro n hn
    simp only [A, src, mem_filter, mem_Icc]
    rcases mem_union.mp hn with h | h
    · simp only [S, sm, src, mem_filter, mem_Icc] at h
      refine ⟨⟨h.1, ?_⟩, fun q hq hd => le_trans (h.2 q hq hd) (by omega)⟩
      intro hd
      have := h.2 p hp hd
      omega
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simp only [T, sm, src, mem_filter, mem_Icc] at hx
    have small : tiny t (b*x) := by
      intro q hq hd
      rcases hq.dvd_mul.mp hd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq hb).mp h]
        exact hbt
      have := hx.2 q hq h
      omega
    exact ⟨⟨⟨⟨Nat.mul_pos hb.pos hx.1.1.1, (Nat.mul_le_mul_left b hx.1.1.2).trans hNK⟩,
      (av_mul clr c hb hsb x).mpr hx.1.2⟩, fun hd => htp.not_ge (small p hp hd)⟩, small⟩
  have h := card_le_card subset
  rw [card_union_of_disjoint disj, card_image_of_injective _ inj] at h
  exact h

lemma no_elements (s : ℕ) (z : ℤ) :
    (src clr c s 0).card = 0 ∧ (tgt clr c s z 0).card = 0 := by
  simp [src, tgt]

lemma small_eq {N : ℕ} (h : N ≤ p) :
    sm clr c p N = src clr c p N := by
  apply filter_true_of_mem
  intro n hn q hq hd
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hn).1
  exact (Nat.le_of_dvd hl hd).trans (hu.trans h)

lemma reserve_step (hp : p.Prime) (hc : clr p = c) (hprev : Prev clr c s p)
    (hb : b.Prime) (hsb : s < b) (hbp : b < p) (N : ℕ) :
    (sm clr c s N).card + (sm clr c s (N/p)).card ≤ (sm clr c p N).card := by
  have hNK : b*(N/p) ≤ N := (Nat.mul_le_mul_right _ hbp.le).trans (Nat.mul_div_le N p)
  apply (reserve clr c hp hb hsb le_rfl hbp hNK).trans
  unfold sm
  rw [next_src clr c hp hc hprev]
  apply card_le_card
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
    fun q hq hd => ((mem_filter.mp hn).2 q hq hd).trans hbp.le⟩

end
end Erdos708.Double.PDisc
