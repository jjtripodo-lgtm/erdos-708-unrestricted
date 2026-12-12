module
public import Erdos708.ClockOdd

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset
open scoped Classical
noncomputable section

/-- Every cell bounds all greater real lengths, not just integer lengths.
The final two scalars control the entire unbounded power tail. -/
structure Envelope (L : ℝ → ℝ) (m k p : ℕ) (f u : ℕ → ℝ) (F U : ℝ) : Prop where
  cells : ∀ j ≤ k, ∀ t T : ℝ, 0 < T → (j:ℝ) ≤ m*L T →
    error (density p) p t T ≤ f j ∧ -error (density p) p t T ≤ u j
  tail : ∀ t T : ℝ, 0 < T → (k:ℝ) ≤ m*L T →
    error (density p) p t T * (m*L T/k)^8 ≤ F ∧
    -error (density p) p t T * (m*L T/k)^8 ≤ U

variable {L : ℝ → ℝ} {m k p s : ℕ} {f u f' u' : ℕ → ℝ} {F U F' U' : ℝ}

theorem Envelope.start
    (init : ∀ j ≤ k, ∀ T : ℝ, 0 < T → (j:ℝ) ≤ m*L T → 1/T ≤ f j ∧ 1/T ≤ u j)
    (tail : ∀ T : ℝ, 0 < T → (k:ℝ) ≤ m*L T →
      1/T * (m*L T/k)^8 ≤ F ∧ 1/T * (m*L T/k)^8 ≤ U) :
    Envelope L m k 2 f u F U := by
  constructor
  · intro j hj t T hT hw
    obtain ⟨a,b⟩ := initial_error t T hT
    obtain ⟨c,d⟩ := init j hj T hT hw
    exact ⟨a.trans c,b.trans d⟩
  · intro t T hT hw
    obtain ⟨a,b⟩ := initial_error t T hT
    obtain ⟨c,d⟩ := tail T hT hw
    have hn : 0 ≤ ((m:ℝ)*L T/k)^8 := even_two.mul_right 4 |>.pow_nonneg _
    exact ⟨(mul_le_mul_of_nonneg_right a hn).trans c,(mul_le_mul_of_nonneg_right b hn).trans d⟩

/-- Real inequalities certified by a single prime row. The first
alternative in lower covers the trivial zero-survivor bound. -/
structure GridStep (L : ℝ → ℝ) (m k p s : ℕ) (f u f' u' : ℕ → ℝ) (F U F' U' : ℝ) :
    Prop where
  width : s ≤ k
  delta : 0 ≤ m*L p ∧ m*L p < (k:ℝ) ∧ m*L p ≤ (s:ℝ)
  step : ∀ T : ℝ, 0 < T → L (T/p) = L T - L p
  lower : ∀ j ≤ k, density p ≤ f' j ∨
    (s ≤ j ∧ f j + u (j-s) / p ≤ f' j)
  upper : ∀ j ≤ k, u j + (if j < s then density (p-1) else f (j-s)) / p ≤ u' j
  fpos : 0 ≤ F
  upos : 0 ≤ U
  ftail : F + ((k:ℝ)/(k-m*L p))^8 * max U (u (k-s)) / p ≤ F'
  utail : U + ((k:ℝ)/(k-m*L p))^8 * max F (f (k-s)) / p ≤ U'

private theorem tail_scale {x a b e u v : ℝ}
    (h : 0 < x) (ha : 0 ≤ a) (ha' : a < x) (hb : x ≤ b) (hu : 0 ≤ u)
    (small : e ≤ v) (big : x ≤ b-a → e * ((b-a)/x)^8 ≤ u) :
    e * (b/x)^8 ≤ (x/(x-a))^8 * max u v := by
  have hd : 0 < x-a := sub_pos.mpr ha'
  have h₁ : 0 ≤ x/(x-a) := by positivity
  have h₂ : 0 ≤ b-a := by linarith
  have hb' : 0 < b := h.trans_le hb
  have h₃ : 0 ≤ (x/(x-a))^8 := by positivity
  by_cases he : e ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg he (by positivity))
      (mul_nonneg h₃ (hu.trans (le_max_left _ _)))
  have he' := le_of_not_ge he
  by_cases hc : x ≤ b-a
  · have hineq : b/x ≤ x/(x-a) * ((b-a)/x) := by
      field_simp
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hb)]
    calc
      _ ≤ e * (x/(x-a) * ((b-a)/x))^8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hineq 8) he'
      _ = (x/(x-a))^8 * (e * ((b-a)/x)^8) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((big hc).trans (le_max_left _ _)) h₃
  have hineq : b/x ≤ x/(x-a) := by
    field_simp
    nlinarith only [mul_nonneg hd.le (show 0 ≤ x-(b-a) by linarith),sq_nonneg a]
  rw [mul_comm e]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hineq 8)
    (small.trans (le_max_right _ _)) he' h₃

theorem density_update (hp : p.Prime) : density p = density (p-1) - density (p-1)/p := by
  cases p with
  | zero => exact False.elim (Nat.not_prime_zero hp)
  | succ n => rw [density,ite_eq_left hp]; rfl

theorem Envelope.advance (hp : p.Prime) (G : GridStep L m k p s f u f' u' F U F' U')
    (H : Envelope L m k (p-1) f u F U) :
    Envelope L m k p f' u' F' U' := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hk : 0 < (k:ℝ) := G.delta.1.trans_lt G.delta.2.1
  have step (t T : ℝ) (hT : 0 < T) :
      error (density p) p t T = error (density (p-1)) (p-1) t T +
        -error (density (p-1)) (p-1) (t/p) (T/p) / p := by
    rw [density_update hp]
    exact error_step hp _ _ _ hT
  have child (j : ℕ) (hjs : s ≤ j) (T : ℝ) (hT : 0 < T) (hw : (j:ℝ) ≤ m*L T) :
      ((j-s:ℕ):ℝ) ≤ m*L (T/p) := by
    rw [Nat.cast_sub hjs,G.step T hT,mul_sub]
    exact sub_le_sub hw G.delta.2.2
  constructor
  · intro j hj t T hT hw
    obtain ⟨h₁,h₂⟩ := H.cells j hj t T hT hw
    constructor
    · rcases G.lower j hj with hg|⟨hjs,hg⟩
      · exact (error_le _ _ _ _ hT).trans hg
      have h₃ := (H.cells (j-s) (by omega) (t/p) (T/p) (div_pos hT hp')
        (child _ hjs T hT hw)).2
      rw [step t T hT]
      exact (add_le_add h₁ (div_le_div_of_nonneg_right h₃ hp'.le)).trans hg
    · rw [step t T hT,neg_add,←neg_div,neg_neg]
      apply le_trans _ (G.upper j hj)
      refine add_le_add h₂ (div_le_div_of_nonneg_right ?_ hp'.le)
      split
      · exact error_le _ _ _ _ (div_pos hT hp')
      · rename_i hjs
        exact (H.cells (j-s) (by omega) (t/p) (T/p) (div_pos hT hp')
          (child _ (le_of_not_gt hjs) T hT hw)).1
  intro t T hT hw
  obtain ⟨h₁,h₂⟩ := H.tail t T hT hw
  obtain ⟨h₃,h₄⟩ := H.cells (k-s) (by omega) (t/p) (T/p) (div_pos hT hp')
    (child _ G.width T hT hw)
  have hw' : m*L (T/p) = m*L T - m*L p := by rw [G.step T hT,mul_sub]
  have ht (h : (k:ℝ) ≤ m*L T - m*L p) :=
    H.tail (t/p) (T/p) (div_pos hT hp') (hw'.symm ▸ h)
  rw [step t T hT,neg_add,←neg_div,neg_neg,add_mul,add_mul,div_mul_eq_mul_div,
    div_mul_eq_mul_div]
  constructor
  · apply le_trans _ G.ftail
    refine add_le_add h₁ (div_le_div_of_nonneg_right
      (tail_scale hk G.delta.1 G.delta.2.1 hw G.upos h₄ ?_) hp'.le)
    intro h
    rw [← hw']
    exact (ht h).2
  · apply le_trans _ G.utail
    refine add_le_add h₂ (div_le_div_of_nonneg_right
      (tail_scale hk G.delta.1 G.delta.2.1 hw G.fpos h₃ ?_) hp'.le)
    intro h
    rw [← hw']
    exact (ht h).1

theorem skip_gap {q : ℕ} (hpq : q ≤ p)
    (skip : ∀ n : ℕ, q < n → n ≤ p → ¬n.Prime) :
    density p = density q ∧ error (density p) p = error (density q) q := by
  induction p, hpq using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ p h ih =>
    have hn := skip _ (by omega) le_rfl
    obtain ⟨hd,he⟩ := ih (fun n h1 h2 ↦ skip n h1 (by omega))
    rw [density,ite_eq_right hn]
    refine ⟨hd,Eq.trans ?_ he⟩
    funext t T
    exact error_not_prime hn _ _ _

theorem Envelope.skip {q : ℕ} (H : Envelope L m k q f u F U) (hpq : q ≤ p)
    (skip : ∀ n : ℕ, q < n → n ≤ p → ¬n.Prime) :
    Envelope L m k p f u F U := by
  have he := (skip_gap hpq skip).2
  constructor
  · intro j hj t T hT hw
    rw [he]
    exact H.cells _ hj t T hT hw
  · intro t T hT hw
    rw [he]
    exact H.tail t T hT hw

end
end Erdos708.ProductClock
