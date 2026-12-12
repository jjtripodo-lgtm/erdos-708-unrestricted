module
public import Erdos708.FloorTail

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


def qH (g : ℝ → ℝ) (H t : ℝ) : ℝ := t^2*(H-g t)

def qSlope (g : ℝ → ℝ) (H z : ℝ) := z*(2*(H-g z)-1)
def qBias (g : ℝ → ℝ) (H z : ℝ) := z^2*(1-H+g z)

/-- For H = harmonic z, H - log z ≤ 1, so this is a global supporting line. -/
theorem supporting {g : ℝ → ℝ} (h : LogLaws g) {H z t : ℝ}
    (hz : 0 < z) (ht : 0 < t) (hc : H-g z ≤ 1) :
    qH g H t ≤ qSlope g H z*t+qBias g H z := by
  have hl := mul_le_mul_of_nonneg_left (h.tangent ht hz) ht.le
  have he := mul_le_mul_of_nonneg_left hc (sq_nonneg (t-z))
  unfold qH qSlope qBias
  linarith only [hl,he]

theorem affine_cap {a b t m c : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (hl : m*a+c ≤ 0) (hu : m*b+c ≤ 0) : m*t+c ≤ 0 := by
  rcases le_total m 0 with h | h
  · linarith only [hl,mul_le_mul_of_nonpos_left ha h]
  linarith only [hu,mul_le_mul_of_nonneg_left hb h]

/-- Finite cell test for a source minus a compressed kernel At+B.
The plus sign on A and B means they already contain the negative of the input. -/
def Endpoints (a b : ℝ) (f : ℝ → ℝ) : Prop := f a ≤ 0 ∧ f b ≤ 0

namespace Endpoints
variable {a b t A B z H : ℝ}

theorem count (ha : a ≤ t) (hb : t ≤ b)
    (he : Endpoints a b (fun u => A*u+B)) :
    A*t+B ≤ 0 := affine_cap ha hb he.1 he.2

theorem firstPlus (ha : a ≤ t) (hb : t ≤ b)
    (he : Endpoints a b (fun u => u^2+A*u+B)) :
    t^2+A*t+B ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := he
  have h := affine_cap (m := 2*t+A) (c := B-t^2) ha hb
    (by linarith only [h₁,sq_nonneg (a-t)]) (by linarith only [h₂,sq_nonneg (b-t)])
  linarith only [h]

theorem firstMinus (ha : a ≤ t) (hb : t ≤ b)
    (he : Endpoints a b (fun u => -2*z*u+z^2+A*u+B)) :
    -(t^2)+A*t+B ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := he
  have h := affine_cap (m := A-2*z) (c := B+z^2) ha hb
    (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [h,sq_nonneg (t-z)]

theorem secondPlus {g : ℝ → ℝ} (h : LogLaws g) (ha : a ≤ t) (hb : t ≤ b)
    (ht : 0 < t) (hz : 0 < z) (hc : H-g z ≤ 1)
    (he : Endpoints a b (fun u => qSlope g H z*u+qBias g H z+A*u+B)) :
    qH g H t + A*t+B ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := he
  have he' := affine_cap (m := A+qSlope g H z) (c := B+qBias g H z) ha hb
    (by linarith only [h₁]) (by linarith only [h₂])
  linarith only [he',supporting h hz ht hc]

theorem secondMinus {g : ℝ → ℝ} (h : LogLaws g) (ha : a ≤ t) (hb : t ≤ b)
    (ha' : 0 < a) (hc : H-g t ≤ 1)
    (he : Endpoints a b (fun u => -qH g H u+A*u+B)) :
    -qH g H t+A*t+B ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := he
  have ht := ha'.trans_le ha
  have he' := affine_cap (m := A-qSlope g H t) (c := B-qBias g H t) ha hb
    (by linarith only [h₁,supporting h ht ha' hc])
    (by linarith only [h₂,supporting h ht (ht.trans_le hb) hc])
  unfold qH qBias qSlope at *
  linarith only [he']

end Endpoints

theorem harmonic_nat (g : ℝ → ℝ) (h : LogLaws g) (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Icc 1 n, (1:ℝ)/j) - g n ≤ 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      simp [h.one]
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp), Nat.cast_succ]
    have hp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hn' : 0 < (n:ℝ)+1 := by linarith
    have hh : 1/((n:ℝ)+1) ≤ g (n+1)-g n := by
      apply (div_le_iff₀ hn').mpr
      linarith only [h.tangent hn' hp]
    linarith only [hh,ih (by omega)]

theorem harmonic_cap {g : ℝ → ℝ} (h : LogLaws g) {z : ℝ} (hz : 1 ≤ z) :
    harmonic z - g z ≤ 1 := by
  have hz' : 0 ≤ z := by linarith
  have hn : 1 ≤ ⌊z⌋₊ := (Nat.le_floor_iff hz').mpr (by simpa using hz)
  have hp : (0:ℝ)<⌊z⌋₊ := by exact_mod_cast hn
  unfold harmonic rows
  linarith only [harmonic_nat g h _ hn, h.mono hp (Nat.floor_le hz')]

end
end Erdos708.FloorKernels
