module
public import Erdos708.SlimClockStep

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock.Compact
noncomputable section

/-- Signed envelope after a given prime cutoff. The function L T means
log T + 1/5, and z = V/κ is the reciprocal product clock. The signed
error E is V minus the survivor density on [r,r+T). -/
structure SignedBound (g f h L : ℝ → ℝ) (z : ℝ) (E : ℝ → ℝ → ℝ) : Prop where
  lower : ∀ r T : ℝ, 0 < T → E r T ≤ charge g h (L T) z
  upper : ∀ r T : ℝ, 0 < T → 19/20 ≤ time (L T) z → -E r T ≤ charge f h (L T) z

namespace SignedBound
variable {g f h L : ℝ → ℝ} {a b x p κ : ℝ} {E F : ℝ → ℝ → ℝ}

/-- One exact prime step, including inactive lower children (where
the sieve count is bounded below simply by zero). -/
theorem extend (B : SignedBound g f h L b E) (r : PrimeStep a b x p)
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ)
    (cap : ∀ r T : ℝ, 0 < T → F r T ≤ a*κ)
    (next : ∀ r T : ℝ, 0 < T → F r T = E r T + (-E (r/p) (T/p))/p)
    (log_step : ∀ T : ℝ, 0 < T → L (T/p) = L T - x) :
    SignedBound g f h L a F := by
  obtain ⟨ha,hab,_,_,_⟩ := r.bounds
  have hp : 0 < p := by linarith [r.large]
  constructor
  · intro y T hT
    rcases lt_or_ge (time (L T) a) 2 with h0 | h0
    · unfold charge
      rw [init _ h0]
      exact (cap y T hT).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (D.h_nonneg _)))
    have hT' := div_pos hT hp
    have hu : 19/20 ≤ time (L (T/p)) b := by
      rw [log_step _ hT]
      have ht : 0 < time (L T) a := by linarith only [h0]
      obtain ⟨h1,_,h2,_⟩ := r.child_time ht
        (show a ∈ Set.Icc a b from ⟨le_rfl,hab⟩)
      linarith only [h0,h1,h2]
    have child := B.upper (y/p) (T/p) hT' hu
    rw [log_step _ hT] at child
    rw [next y T hT]
    exact D.signed r h0 (B.lower _ _ hT) child
  · intro y T hT h0
    have child := B.lower (y/p) (T/p) (div_pos hT hp)
    rw [log_step _ hT] at child
    rw [next y T hT,show -(E y T + -E (y/p) (T/p)/p) =
         -E y T + E (y/p) (T/p)/p by ring]
    exact A.signed r h0 (B.upper _ _ hT ((h0.trans
      (time_up ha (by linarith only [h0]) hab)))) child

/-- Propagation through arbitrary increasing integer cutoffs, allowing
composite indices at which the sieve and clock stay unchanged. -/
theorem chain {n₀ : ℕ} {z : ℕ → ℝ} {err : ℕ → ℝ → ℝ → ℝ}
    (D : Profiles g f h 2) (A : Profiles f g h (19/20))
    (init : ∀ t : ℝ, t < 2 → g t = κ)
    (base : SignedBound g f h L (z n₀) (err n₀))
    (cap : ∀ n ≥ n₀, ∀ r T : ℝ, 0 < T → err (n+1) r T ≤ z (n+1)*κ)
    (rel : ∀ n ≥ n₀,
      (z (n+1) = z n ∧ err (n+1) = err n) ∨
      ∃ x p : ℝ, PrimeStep (z (n+1)) (z n) x p ∧
        (∀ r T : ℝ, 0 < T → err (n+1) r T =
          err n r T + (-err n (r/p) (T/p))/p) ∧
        (∀ T : ℝ, 0 < T → L (T/p) = L T - x))
    {N : ℕ} (hn : n₀ ≤ N) : SignedBound g f h L (z N) (err N) := by
  induction N, hn using Nat.le_induction with
  | base => exact base
  | succ n h ih =>
    rcases rel n h with ⟨hz,he⟩ | ⟨x,p,hp,he,hl⟩
    · rw [hz,he]
      exact ih
    · exact ih.extend hp D A init (cap n h) he hl

end SignedBound
end
end Erdos708.ProductClock.Compact
