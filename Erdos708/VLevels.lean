module
public import Erdos708.VEnvelope
public import Erdos708.VRate

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Recip
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section

variable {p n N : ℕ} {a b x y κ : ℝ} {L : ℝ → ℝ}


theorem expand_err {a : ℝ} (ha : 6 ≤ a) :
    1/(1-1/(2*a^2))-1 ≤ 51/100/a^2 := by
  have ha0 : 0 < a := by linarith
  have hh : 1/(2*a^2) ≤ 1/72 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hd : 0 < 1-1/(2*a^2) := by linarith
  rw [sub_le_iff_le_add,div_le_iff₀ hd]
  field_simp
  nlinarith

theorem extend_upper (D : LogRules L) (hx : 6 ≤ x) (hxy : x ≤ y) :
    upper L κ x ≤ upper L κ y :=
  sub_nonneg.mp (le_trans (mul_nonneg (by norm_num)
    (div_nonneg (sub_nonneg.mpr hxy) (by linarith : 0 ≤ y))) (upper_speed D hx hxy))

theorem upper_at (D : LogRules L) (E : Compact.Estimates κ L) (M : Marks L)
    (S : SmallProducts κ L) (hn : 599 ≤ n) : mass L n ≤ upper L κ (L n) := by
  have hh : ∀ r : ℕ, 599 ≤ r → 1-1/(2*(L r)^2) ≤ density r / κ * L r →
      mass L r ≤ upper L κ (L r) := by
    intro r hr h
    have hr6 := M.l599.trans (D.mono (by norm_num)
      (show (599:ℝ) ≤ r by exact_mod_cast hr))
    have hr0 : 0 < L r := by linarith
    have hl : 1/(2*(L r)^2) < 1 := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    exact (mass_max D E.pos hr0 h hl).trans (add_le_add_right (expand_err hr6) _)
  induction n, hn using Nat.le_induction with
  | base =>
    apply hh _ le_rfl
    norm_num only [Nat.cast_ofNat]
    exact S.last
  | succ n hn ih =>
    by_cases hp : (n+1).Prime
    · have h : 600 < n+1 := by
        have : n+1 ≠ 600 := by
          intro he
          have h2 : 2 ∣ n+1 := by omega
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
          omega
        omega
      exact hh _ (by omega) (E.lower _ h hp)
    have he : mass L (n+1) = mass L n := by rw [mass,density,ite_eq_right hp,mass]
    rw [he]
    exact ih.trans (extend_upper D
      (M.l599.trans (D.mono (by norm_num) (by exact_mod_cast hn)))
      (D.mono (by exact_mod_cast (show 0 < n by omega)) (by simp)))

theorem upper_real (D : LogRules L) (E : Compact.Estimates κ L) (M : Marks L)
    (S : SmallProducts κ L) (hy : 599 ≤ y) : mass L ⌊y⌋₊ ≤ upper L κ (L y) := by
  have h : 599 ≤ ⌊y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hy)
  have hb : (599:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h
  exact (upper_at D E M S h).trans (extend_upper D
    (M.l599.trans (D.mono (by norm_num) hb))
    (D.mono (by linarith) (Nat.floor_le (by linarith))))

theorem lower_at (D : LogRules L) (E : Compact.Estimates κ L)
    (hn : 600 ≤ n) : lower L κ (L n) ≤ mass L n :=
  mass_min D E.pos (D.pos _ (by exact_mod_cast (show 1 < n by omega))) (clock_hi D E hn)


end
end Erdos708.ProductClock.Recip

