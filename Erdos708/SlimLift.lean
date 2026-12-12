module
public import Erdos708.SlimTrap
public import Erdos708.ClockSampling

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 1000000
namespace Erdos708.Slim
open Erdos708.ProductClock

private theorem sub_lower {a b : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : (a:ℝ) - b ≤ x) : ((a-b:ℕ):ℝ) ≤ x := by
  rcases le_total b a with hb|hb
  · rwa [Nat.cast_sub hb]
  · rw [Nat.sub_eq_zero_of_le hb, Nat.cast_zero]
    exact hx

private theorem sub_upper {a b : ℕ} {x : ℝ} (h : x ≤ (a:ℝ) - b) :
    x ≤ ((a-b:ℕ):ℝ) := by
  apply h.trans
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (by omega : a ≤ a-b+b)

private theorem lift_step {l u a b : ℕ → ℕ} {g f : ℝ → ℝ}
    {n : ℕ} (hn : 800 ≤ n) (hn' : n < 3600)
    (hnn : 0 ≤ knot g (n+1)) (ht : Trap g f)
    (h : trapezoid l u a b n = true)
    (hg : (l n : ℝ) ≤ S*knot g n ∧ S*knot g n ≤ u n)
    (hf : ∀ q ∈ [n-400,n-400+1], (a q : ℝ) ≤ S*knot f q ∧ S*knot f q ≤ b q) :
    (l (n+1):ℝ) ≤ S*knot g (n+1) ∧ S*knot g (n+1) ≤ u (n+1) := by
  unfold trapezoid at h
  dsimp only [G] at h
  obtain ⟨hl,_,hu,_⟩ := of_decide_eq_true h
  have hf₀ := hf (n-400) (by simp)
  have hf₁ := hf (n-400+1) (by simp)
  have hnn' := mul_nonneg Spos.le hnn
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hn1 : 0 < ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [hl, hu]
  constructor
  · apply (round_down _ _ (Nat.succ_pos n)).trans
    apply (div_le_iff₀ hn1).mpr
    apply sub_lower (mul_nonneg hnn' hn1.le)
    have hav := round_up (b (n-400)+b (n-400+1)) 2 (by decide)
    push_cast at hav ⊢
    linarith only [mul_le_mul_of_nonneg_left (ht n hn hn').1 Spos.le,
      mul_le_mul_of_nonneg_left hg.1 hn0, hf₀.2,hf₁.2,hav]
  · apply le_trans _ (round_up _ _ (Nat.succ_pos n))
    apply (le_div_iff₀ hn1).mpr
    apply sub_upper
    have hav := round_down (a (n-400)+a (n-400+1)) 2 (by decide)
    have herr := round_up S (3*400^2) (by decide)
    push_cast at hav herr ⊢
    linarith only [mul_le_mul_of_nonneg_left (ht n hn hn').2 Spos.le,
      mul_le_mul_of_nonneg_left hg.2 hn0,hf₀.1,hf₁.1,hav,herr]

theorem gridBounds_of_ladder {g f : ℝ → ℝ} {κ : ℝ}
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (hg : ∀ n ≤ 800, knot g n = κ)
    (hf : ∀ n : ℕ, 380 ≤ n → n ≤ 800 → knot f n = 800/(n:ℝ)-κ)
    (ng : ∀ n ≤ 3600, 0 ≤ knot g n)
    (nf : ∀ n : ℕ, 380 ≤ n → n ≤ 3600 → 0 ≤ knot f n)
    (gt : Trap g f) (ft : Trap f g) : GridBounds g f := by
  have hp := ladder_pass
  rw [ladder, Bool.and_eq_true] at hp
  obtain ⟨iniP,stepP⟩ := hp
  suffices both : ∀ n : ℕ, n ≤ 3600 →
      ((D0 n:ℝ) ≤ S*knot g n ∧ S*knot g n ≤ D1 n) ∧
      (380 ≤ n → (A0 n:ℝ) ≤ S*knot f n ∧ S*knot f n ≤ A1 n)
    from ⟨fun n hn => (both n hn).1,fun n h hn => (both n hn).2 h⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n ≤ 800
    · have hi := span_elim iniP (Nat.zero_le n) (by omega)
      unfold ini at hi
      rw [Bool.and_eq_true] at hi
      obtain ⟨hd,ha⟩ := hi
      obtain ⟨he,he'⟩ := of_decide_eq_true hd
      constructor
      · rw [he,he',hg _ h]; exact hk
      intro h3
      rw [ite_eq_right (not_lt.mpr h3)] at ha
      obtain ⟨ha₀,ha₁⟩ := of_decide_eq_true ha
      rw [ha₀,ha₁]
      have hh : (S:ℝ)*knot f n = (↑(2*G*S:ℕ):ℝ)/n - S*κ := by
        rw [hf n h3 h]
        unfold G
        push_cast
        ring
      constructor
      · apply sub_lower (mul_nonneg Spos.le (nf n h3 hn))
        linarith only [hh, hk.2, round_down (2*G*S) n (by omega)]
      · apply sub_upper
        linarith only [hh, hk.1, round_up (2*G*S) n (by omega)]
    · cases n with
      | zero => omega
      | succ n =>
        have h8 : 800 ≤ n := by omega
        have h36 : n < 3600 := by omega
        have hs := span_elim stepP h8 h36
        rw [recStep, Bool.and_eq_true] at hs
        obtain ⟨h₀,h₁⟩ := hs
        have prev := ih n (by omega) (by omega)
        constructor
        · apply lift_step h8 h36 (ng _ hn) gt h₀ prev.1
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          exact (ih q (by omega) (by omega)).2 (by omega)
        · intro h3
          apply lift_step h8 h36 (nf _ h3 hn) ft h₁ (prev.2 (by omega))
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          exact (ih q (by omega) (by omega)).1

end Erdos708.Slim
