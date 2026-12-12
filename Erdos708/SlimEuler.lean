module
public import Erdos708.SlimCorrection
public import Erdos708.SlimKappa

@[expose] public section


set_option warningAsError true
set_option maxHeartbeats 1400000
namespace Erdos708.Slim

private theorem squeeze (a b : ℝ) (h : ∀ n : ℕ, 1000 ≤ n → a ≤ b + 1/(n:ℝ)) :
    a ≤ b := by
  by_contra! hlt
  have hd : 0 < a-b := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(a-b))
  let n := max 1000 m
  have hn : 1000 ≤ n := le_max_left _ _
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast (le_max_right 1000 m)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc := (div_lt_iff₀ hd).mp (hm.trans_le hm')
  rw [mul_comm] at hc
  have hi := (div_lt_iff₀ hn').mpr hc
  linarith only [hi,h n hn]

theorem euler_bracket {L : ℝ → ℝ} {H : ℕ → ℝ} {γ : ℝ}
    (hs : ∀ n : ℕ, H (n+1) = H n + 1/(n+1:ℝ))
    (hc : ∀ n : ℕ, 1000 ≤ n → γ ≤ H n - L n ∧ H n - L n ≤ γ+1/(n:ℝ))
    (hlog : ∀ x : ℝ, 1 ≤ x →
      let z := 1/(2*x+1)
      2*z ≤ L (x+1)-L x ∧ L (x+1)-L x ≤ 2*z+2*z^3/3+2*z^5/(1-z^2)) :
    H 1000 - L 1000 - 1/2000 + 1/16000000 ≤ γ ∧
      γ ≤ H 1000 - L 1000 - 1/2000 + 1/8000000 := by
  let q (c : ℝ) (n : ℕ) := H n - L n - 1/(2*(n:ℝ)) + 1/(c*(n:ℝ)^2)
  have hm : ∀ n : ℕ, 1000 ≤ n →
      q 16 1000 ≤ q 16 n ∧ q 8 n ≤ q 8 1000 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ n hn ih =>
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have he := correction_step hn' (hlog _ hn').1 (hlog _ hn').2
      refine ⟨ih.1.trans ?_, le_trans ?_ ih.2⟩
      · unfold q
        rw [hs, Nat.cast_succ]
        linarith only [he.1]
      · unfold q
        rw [hs, Nat.cast_succ]
        linarith only [he.2]
  suffices hq : q 16 1000 ≤ γ ∧ γ ≤ q 8 1000 by
    unfold q at hq
    norm_num at hq ⊢
    exact hq
  constructor
  · apply squeeze
    intro n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hh : 1/(16*(n:ℝ)^2) ≤ 1/(2*(n:ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [hn']
    apply (hm n hn).1.trans
    unfold q
    linarith only [(hc n hn).2,hh]
  · apply squeeze
    intro n hn
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hh : 1/(2*(n:ℝ)) ≤ 1/(n:ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith only [hn']
    have hp : 0 ≤ 1/(8*(n:ℝ)^2) := by positivity
    apply le_trans _ (add_le_add_left (hm n hn).2 (1/(n:ℝ)))
    unfold q
    linarith only [(hc n hn).1,hh,hp]

end Erdos708.Slim
