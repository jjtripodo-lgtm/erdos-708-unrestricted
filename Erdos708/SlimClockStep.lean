module
public import Erdos708.ClockLocal

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock.Compact
open Set
noncomputable section

/-- Reciprocal-product clock bounds. b is V(old)/κ, a is V(new)/κ;
x is log p. Only the Rosser--Schoenfeld product error is needed here. -/
structure PrimeStep (a b x p : ℝ) : Prop where
  large : 600 < p
  logLarge : 639/100 < x
  oldPos : 0 < b
  clock : a = b - b/p
  upper : b*x ≤ 1 + 1/(2*x^2)
  lower : 1 - 1/(2*x^2) ≤ a*x

namespace PrimeStep
variable {a b x p : ℝ}

theorem bounds (r : PrimeStep a b x p) :
    0 < a ∧ a ≤ b ∧ b ≤ 16/100 ∧ b^2 ≤ 1004/1000*a^2 ∧
      b*x ≤ 1 + 52/100*a^2 := by
  have hp := r.large
  have hx := r.logLarge
  have hb := r.oldPos
  have hc := r.clock
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have hxb : 1/(2*x^2) < 13/1000 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hax : 987/1000 < a*x := by linarith [r.lower]
  have ha := pos_of_mul_pos_left (show 0 < a*x by linarith) hx0.le
  have hab : a ≤ b := by linarith [div_nonneg hb.le hp0.le]
  have hbu : b ≤ 16/100 := by
    nlinarith [r.upper]
  have hq : b/p < b/600 := by
    apply (div_lt_div_of_pos_left hb (by norm_num) hp)
  have hcmp : b^2 ≤ 1004/1000*a^2 := by
    have aux : 599/600*b ≤ a := by linarith
    have hy := mul_self_le_mul_self (by positivity) aux
    nlinarith [sq_nonneg b]
  refine ⟨ha,hab,hbu,hcmp,r.upper.trans (add_le_add_right ?_ _)⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have hs := mul_self_le_mul_self (by norm_num) hax.le
  nlinarith only [hs]

theorem child_time (r : PrimeStep a b x p) {w z : ℝ}
    (h0 : 0 < time w a) (hz : z ∈ Icc a b) :
    time w z - 1 - 52/100*z^2 ≤ time (w-x) b ∧
    0 ≤ 52/100*z^2 ∧ 52/100*z^2 ≤ 15/1000 ∧ b^2 ≤ 1004/1000*z^2 := by
  obtain ⟨ha,_,hb,hcmp,hbx⟩ := r.bounds
  have haz := mul_self_le_mul_self ha.le hz.1
  have hzb := mul_self_le_mul_self (ha.le.trans hz.1) (hz.2.trans hb)
  have htx := time_up ha h0 hz.1
  have htz := time_up (ha.trans_le hz.1) (h0.trans_le htx) hz.2
  rw [show time (w-x) b = time w b - b*x by unfold time; ring]
  exact ⟨by linarith only [haz,hbx,htz], by positivity, by linarith only [hzb],
    by linarith only [haz,hcmp]⟩

end PrimeStep

/-- Local profile obligations. g denotes the current signed error profile,
f the opposite one, h the universal cubic correction; T is 2 or 19/20.
No statement about primes, finite sieves or increasing the clock appears
among these hypotheses. -/
structure Profiles (g f h : ℝ → ℝ) (T : ℝ) : Prop where
  pos : 0 < T
  g_nonneg : ∀ t, T ≤ t → 0 ≤ g t
  f_nonneg : ∀ t, T-1-15/1000 ≤ t → 0 ≤ f t
  h_nonneg : ∀ t, 0 ≤ h t
  g_mono : ∀ u v, T ≤ u → u ≤ v → g v ≤ g u
  h_mono : ∀ u v, u ≤ v → h v ≤ h u
  local_data : ∀ t, T ≤ t → ∃ m k M : ℝ,
    0 < m ∧ 0 ≤ k ∧ falls g t m ∧ falls h t k ∧
    t*m = g t + f (t-1) ∧
    (∀ u d : ℝ, 0 ≤ d → d ≤ 15/1000 → t-1-d ≤ u →
      f u ≤ f (t-1) + d*M) ∧
    52/100*M + 1004/1000*h (t-1-15/1000) < 8*m - 3*h t + t*k

namespace Profiles
variable {g f h : ℝ → ℝ} {T a b x p w : ℝ}

theorem differential (P : Profiles g f h T) (r : PrimeStep a b x p)
    (ht : T ≤ time w a) (z : ℝ) (hz : z ∈ Ico a b) :
    ∃ m k : ℝ, falls g (time w z) m ∧ falls h (time w z) k ∧ 0 < m+z^2*k ∧
      g (time w z) + 3*z^2*h (time w z) +
        (f (time (w-x) b) + b^2*h (time (w-x) b)) <
      (time w z + 8*z^2)*(m+z^2*k) := by
  obtain ⟨ha,_,_,_,_⟩ := r.bounds
  have ht0 := P.pos.trans_le ht
  have htz := ht.trans (time_up ha ht0 hz.1)
  have hz0 := ha.trans_le hz.1
  obtain ⟨m,k,M,hm,hk,hgm,hhk,he,hf,hgain⟩ := P.local_data _ htz
  refine ⟨m,k,hgm,hhk,by positivity,?_⟩
  obtain ⟨hu,hd0,hdu,hcmp⟩ := r.child_time ht0 (show z ∈ Icc a b from ⟨hz.1,hz.2.le⟩)
  have hfu := hf _ _ hd0 hdu hu
  have hhu := P.h_mono _ (time (w-x) b)
    (show time w z - 1 - 15/1000 ≤ _ by linarith only [hu,hdu])
  have hcu := mul_le_mul hcmp hhu (P.h_nonneg _) (by positivity)
  have hgainz := mul_lt_mul_of_pos_left hgain (sq_pos_of_pos hz0)
  have hplus : 0 ≤ z^4*k := by positivity
  linarith only [he,hfu,hcu,hgainz,hplus]

/-- The universal sieve induction step. The decreasing-time substitution
z = V/κ has made the clock change exactly b/p. -/
theorem transfer (P : Profiles g f h T) (r : PrimeStep a b x p)
    (ht : T ≤ time w a) :
    charge g h w b + charge f h (w-x) b / p ≤ charge g h w a := by
  obtain ⟨ha,hab,_,_,_⟩ := r.bounds
  obtain ⟨hu,_,hd,_⟩ := r.child_time (P.pos.trans_le ht)
    (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
  have htu : T-1-15/1000 ≤ time (w-x) b := by linarith only [hu,hd,ht]
  have hc : 0 ≤ f (time (w-x) b) + b^2*h (time (w-x) b) :=
    add_nonneg (P.f_nonneg _ htu) (mul_nonneg (sq_nonneg b) (P.h_nonneg _))
  have h1 := clock_descent ha hab (P.pos.trans_le ht) hc
    (fun u v hu huv ↦ P.g_mono u v (ht.trans hu) huv)
    (fun u v _ huv ↦ P.h_mono u v huv)
    (fun t ht' ↦ ⟨P.g_nonneg t (ht.trans ht'),P.h_nonneg _⟩)
    (P.differential r ht)
  rw [show b-a = b/p by linarith only [r.clock]] at h1
  rw [show charge f h (w-x) b / p =
      b/p * (f (time (w-x) b) + b^2*h (time (w-x) b)) by
    unfold charge
    ring]
  exact h1

/-- Applying the analytical transfer to the signed discrepancy recurrence. -/
theorem signed (P : Profiles g f h T) (r : PrimeStep a b x p)
    (ht : T ≤ time w a) {old child : ℝ}
    (hs : old ≤ charge g h w b) (hc : child ≤ charge f h (w-x) b) :
    old + child/p ≤ charge g h w a := by
  have hp := r.large
  exact (add_le_add hs (div_le_div_of_nonneg_right hc (by linarith))).trans (P.transfer r ht)

end Profiles
end
end Erdos708.ProductClock.Compact
