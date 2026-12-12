module
public import Erdos708.MomentChild
public import Erdos708.MomentBasic
public import Erdos708.ClockSieve

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
noncomputable section

/-- Active lower and upper bounds. No information is demanded on an
inactive lower child beyond the elementary nonnegative count. -/
structure CorrectBound (g f L : ℝ → ℝ) (K z : ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  lower : ∀ r T : ℝ, 0 < T → 2 ≤ phase (L T) z → E r T ≤ bound g f false K (L T) z
  upper : ∀ r T : ℝ, 0 < T → 19/20 ≤ phase (L T) z → -E r T ≤ bound g f true K (L T) z

namespace CorrectBound
variable {g f L : ℝ → ℝ} {K K' a b x p κ : ℝ} {E F : ℝ → ℝ → ℝ}

theorem phase_mono (C : ClockArgs a b p x a) {w : ℝ} (hw : 0 < phase w a) :
    phase w a ≤ phase w b := by
  have hpos := C.pos
  have hb := C.hz.2
  unfold phase at *
  exact mul_le_mul hb (by linarith) (pos_of_mul_pos_right hw hpos.le).le
    (hpos.trans_le hb).le

theorem extend (B : CorrectBound g f L K b E) (C : ClockArgs a b p x a)
    (D : transfer g f K K' a b p x)
    (cap : ∀ r T : ℝ, 0 < T → E r T ≤ b*g 2)
    (next : ∀ r T : ℝ, 0 < T → F r T = E r T + (-E (r/p) (T/p))/p)
    (log_step : ∀ T : ℝ, 0 < T → L (T/p) = L T - x) :
    CorrectBound g f L K' a F := by
  have hp : 0 < p := by linarith [C.large]
  constructor
  · intro r T hT ht
    have h₁ := B.lower r T hT (ht.trans (phase_mono C (by linarith)))
    have hc : 19/20 ≤ phase (L (T/p)) b := by
      rw [log_step T hT]
      have hh := (C.compare (L T) ((by norm_num : (19:ℝ)/20 ≤ 2).trans ht)).lower
      unfold phase at *
      linarith only [hh,ht]
    have h₂ := B.upper (r/p) (T/p) (div_pos hT hp) hc
    rw [log_step T hT] at h₂
    rw [next _ _ hT]
    apply le_trans _ (D false _ ht)
    exact add_le_add h₁ (div_le_div_of_nonneg_right
      (by simpa only [Bool.not_false,slot,Bool.not_true,Bool.false_eq_true,false_and,ite_false] using h₂) hp.le)
  · intro r T hT ht
    have h₁ := B.upper r T hT (ht.trans (phase_mono C (by linarith)))
    have h₂ : E (r/p) (T/p) ≤ slot g f false K (L T-x) b := by
      rw [←log_step T hT]
      unfold slot
      split
      · exact cap _ _ (div_pos hT hp)
      · rename_i hn
        exact B.lower _ _ (div_pos hT hp) (le_of_not_gt (fun h ↦ hn ⟨rfl,h⟩))
    rw [next _ _ hT,neg_add,←neg_div,neg_neg]
    exact (add_le_add h₁ (div_le_div_of_nonneg_right h₂ hp.le)).trans (D true _ ht)

theorem chain {n₀ : ℕ} {z K : ℕ → ℝ} {err : ℕ → ℝ → ℝ → ℝ}
    (base : CorrectBound g f L (K n₀) (z n₀) (err n₀))
    (cap : ∀ n ≥ n₀, ∀ r T : ℝ, 0 < T → err n r T ≤ z n*g 2)
    (rel : ∀ n ≥ n₀,
      (z (n+1) = z n ∧ K (n+1) = K n ∧ err (n+1) = err n) ∨
      ∃ x p : ℝ, ClockArgs (z (n+1)) (z n) p x (z (n+1)) ∧
        transfer g f (K n) (K (n+1)) (z (n+1)) (z n) p x ∧
        (∀ r T : ℝ, 0 < T → err (n+1) r T =
          err n r T + (-err n (r/p) (T/p))/p) ∧
        (∀ T : ℝ, 0 < T → L (T/p) = L T - x))
    {N : ℕ} (hn : n₀ ≤ N) : CorrectBound g f L (K N) (z N) (err N) := by
  induction N, hn using Nat.le_induction with
  | base => exact base
  | succ n h ih =>
    rcases rel n h with ⟨hz,hk,he⟩ | ⟨x,p,hp,htr,he,hl⟩
    · rw [hz,hk,he]
      exact ih
    · exact ih.extend hp htr (cap n h) he hl

theorem sieve {K : ℕ → ℝ} {log : ℝ → ℝ}
    (hk : 0 < κ) (hg : g 2 = κ)
    (base : CorrectBound g f L (K 600) (density 600/κ) (error (density 600) 600))
    (composite : ∀ n : ℕ, 600 ≤ n → ¬(n+1).Prime → K (n+1) = K n)
    (primes : ∀ n : ℕ, 600 ≤ n → (n+1).Prime →
      ClockArgs (density (n+1)/κ) (density n/κ) (n+1:ℕ) (log (n+1:ℕ)) (density (n+1)/κ) ∧
      transfer g f (K n) (K (n+1)) (density (n+1)/κ) (density n/κ) (n+1:ℕ) (log (n+1:ℕ)))
    (log_step : ∀ p : ℕ, 600 < p → p.Prime → ∀ T : ℝ, 0 < T →
      L (T/p) = L T - log p)
    {N : ℕ} (hn : 600 ≤ N) :
    CorrectBound g f L (K N) (density N/κ) (error (density N) N) := by
  refine chain (z := fun n ↦ density n / κ) (err := fun n ↦ error (density n) n) (K := K)
    base ?_ ?_ hn
  · intro n _ r T hT
    rw [hg,div_mul_cancel₀ _ hk.ne']
    exact error_le _ _ _ _ hT
  intro n h
  by_cases hp : (n+1).Prime
  · right
    obtain ⟨hc,ht⟩ := primes n h hp
    refine ⟨_,_,hc,ht,?_, log_step _ (by omega) hp⟩
    intro r T hT
    rw [density,ite_eq_left hp]
    exact error_step hp _ _ _ hT
  left
  rw [density,ite_eq_right hp]
  refine ⟨rfl,composite _ h hp,?_⟩
  funext r T
  exact error_not_prime hp _ _ _

end CorrectBound
end
end Erdos708.ProductClock.Moment
