module
public import Erdos708.FloorSecant

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


/-- A one-sided floor certificate after evaluator rounding.
The inputs here involve only the kernels, not the prime measure. -/
def SignedCert (g f : ℝ → ℝ) (σ slope bound : ℝ) : Prop :=
  ∃ (P : Mix ℕ) (e d : ℝ), 0 ≤ e ∧ 0 ≤ d ∧ P.linear = slope ∧
    LocalBound 300 e d (fun t => σ*(f t - P.eval t)) ∧
    σ*P.offset g + P.mass*(14/250000) + 1.4*(e+d/300) ≤ bound

def Between (g f : ℝ → ℝ) (s lo hi : ℝ) :=
  SignedCert g f 1 s hi ∧ SignedCert g f (-1) s (-lo)

structure FloorCertificate (g : ℝ → ℝ) (γ : ℝ) : Prop where
  first : Between g id 1 (-0.11-γ) (0.11-γ)
  harmonic : Between g (second g) γ (-0.292+28/250000) (-0.231-28/250000)
  count : Between g (fun _ => 1) 0 0.916 1.081

structure Elementary (a : ℕ → ℝ) (g : ℝ → ℝ) : Prop where
  pos : ∀ n, 0 ≤ a n
  divisor : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, a d = g n
  mass : MassBound a 1.4
  ll : LogLaws g
  cap : g 250000 ≤ 13

variable {a : ℕ → ℝ} {g f : ℝ → ℝ} {s lo hi γ X : ℝ}

theorem Between.pay (C : Between g f s lo hi) (H : Elementary a g)
    (hx : 250000 ≤ X) :
    lo ≤ T a X f-g X*s ∧ T a X f-g X*s ≤ hi := by
  have hpos : 0 < X := by linarith
  have hc := factorial_bound H.ll H.cap hx
  obtain ⟨⟨P,e,d,he,hd,hP,hL,hA⟩,⟨Q,r,t,hr,ht,hQ,hR,hB⟩⟩ := C
  have hu := (LP H.divisor hpos hc P (by norm_num : |(1:ℝ)|≤1) H.pos H.mass
    (by norm_num) he hd hL).trans hA
  have hl := (LP H.divisor hpos hc Q (by norm_num : |(-1:ℝ)|≤1) H.pos H.mass
    (by norm_num) hr ht hR).trans hB
  rw [hP] at hu
  rw [hQ] at hl
  constructor <;> linarith

theorem FloorCertificate.first_bound (C : FloorCertificate g γ) (H : Elementary a g)
    (hx : 250000 ≤ X) : |E a X (g X) γ| ≤ 0.11 := by
  obtain ⟨hl,hu⟩ := C.first.pay H hx
  rw [T_first a (by linarith : 0<X) (g X) γ] at hl hu
  apply abs_le.mpr
  constructor <;> linarith

theorem FloorCertificate.psi_bound (C : FloorCertificate g γ) (H : Elementary a g)
    (hx : 250000 ≤ X) :
    0.916*X ≤ ∑ n ∈ rows X, a n ∧ (∑ n ∈ rows X, a n) ≤ 1.081*X := by
  obtain ⟨hl,hu⟩ := C.count.pay H hx
  have hpos : 0 < X := by linarith
  have eq : T a X (fun _ => 1) = (∑ n ∈ rows X, a n)/X := by
    simp only [T, mul_one, div_eq_mul_inv, Finset.sum_mul]
  rw [eq,mul_zero,sub_zero] at hl hu
  exact ⟨(le_div_iff₀ hpos).mp hl,(div_le_iff₀ hpos).mp hu⟩

def tail (g : ℝ → ℝ) (X : ℝ) :=
    (∑ n ∈ rows X, g n/n) - (g X)^2/2

theorem FloorCertificate.second_bound (C : FloorCertificate g γ) (H : Elementary a g)
    (hx : 250000 ≤ X) {η : ℝ} (heta : |tail g X-η| ≤ 28/250000) :
    -0.292 ≤ η-F a (fun n => g n) X (g X) γ ∧
      η-F a (fun n => g n) X (g X) γ ≤ -0.231 := by
  obtain ⟨hl,hu⟩ := C.harmonic.pay H hx
  have hpos : 0 < X := by linarith
  have hh (n : ℕ) (hn : n ∈ rows X) : g (X/n) = g X-g n :=
    H.ll.ratio hpos (by exact_mod_cast ((row_mem hpos.le).mp hn).1)
  rw [T_second H.divisor g hpos (g X) γ hh] at hl hu
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp heta
  unfold tail at ht₁ ht₂
  constructor <;> linarith

end
end Erdos708.FloorKernels
