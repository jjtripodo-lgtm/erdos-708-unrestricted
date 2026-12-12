module
public import Erdos708.MertensDiscretize
public import Erdos708.MertensHarmonic
public import Erdos708.BuchstabExistence

@[expose] public section


/-! A finite normalization estimate for the reciprocal-product clock.
No zeta, Euler-product evaluation or improper integral is used. -/
set_option warningAsError true
namespace Erdos708.Mertens
open Finset FloorKernels Buchstab ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

variable {κ γ y : ℝ}

theorem finite (h : Regular γ) (hc : EulerValue κ) (hy : 250000 ≤ y)
    {r : ℕ} (hr : 4 ≤ r) (hx : 400*(r:ℝ)^4 ≤ Real.log y) :
    |density (primes y)*Real.log y - κ| ≤ 12/r := by
  let m := 100*r^4
  let T := Real.log y/(m:ℝ)
  let u := r^2
  let v := u+r
  have hm : 18 ≤ m := by
    unfold m
    have hr1 : 1 ≤ r^4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have he : Real.log y = m*T := (mul_div_cancel₀ _ hm'.ne').symm
  have ht : 4 ≤ T := by
    unfold T m
    rw [le_div_iff₀ hm']
    unfold m
    push_cast
    linarith
  have hx' : 1 ≤ Real.log y := by
    have hs : (18:ℝ) ≤ m := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_left ht hm'.le]
  have hD := renewal h hy ht he
  obtain ⟨g,f,P⟩ := DelayBuild.exists_equations κ
  obtain ⟨hk,hk'⟩ := P.constant_bounds hc
  have hu : 2 ≤ u := by unfold u; nlinarith
  have hv : 2 ≤ v := by unfold v; omega
  have h25 : 25*v^2 ≤ m := by
    have hle : v ≤ 2*r^2 := by unfold v u; nlinarith
    calc
      25*v^2 ≤ 25*(2*r^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
      _ = m := by unfold m; ring
  have hu25 : 25*u^2 ≤ m :=
    le_trans (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (show u ≤ v by unfold v; omega) 2)) h25
  have hU := at_grid hD hm hu hu25 P.buchstab hc (by linarith) (by linarith)
  have hV := at_grid hD hm hv h25 P.buchstab hc (by linarith) (by linarith)
  have hxz : cutoff T (m*u) ≤ cutoff T (m*v) :=
    cutoff_mono (by linarith) (Nat.mul_le_mul_left _ (by unfold v; omega))
  have h1 : 1 ≤ cutoff T (m*u) := Real.one_le_exp
    (mul_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ T))
  have hu' : (u:ℝ) = (r:ℝ)^2 := by unfold u; push_cast; rfl
  have hv' : (v:ℝ) = (r:ℝ)^2+r := by unfold v; rw [Nat.cast_add,hu']
  have hlx : Real.log (cutoff T (m*u)) = (r:ℝ)^2*Real.log y := by
    rw [cutoff,Real.log_exp,Nat.cast_mul,hu',he]
    ring
  have hlz : Real.log (cutoff T (m*v)) = ((r:ℝ)^2+r)*Real.log y := by
    rw [cutoff,Real.log_exp,Nat.cast_mul,hv',he]
    ring
  rw [hu'] at hU
  rw [hv'] at hV
  exact from_harmonic (listed y) (by exact_mod_cast hr : (4:ℝ) ≤ r) (by linarith)
    h1 hxz hlx hlz (by linarith) (h.charge hy hx') hU hV

theorem normalized (h : Regular γ) (hc : EulerValue κ) (ε : ℝ) (hε : 0 < ε) :
    ∃ y0 : ℝ, ∀ y : ℝ, y0 ≤ y →
      |(∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1-(p:ℝ)⁻¹))*Real.log y - κ| ≤ ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (4+12/ε)
  have h0 : (4:ℝ) < r := by linarith [show (0:ℝ) < 12/ε by positivity]
  have hr0 : (0:ℝ) < r := by linarith
  have hl : 12/(r:ℝ) ≤ ε := by
    rw [div_le_iff₀ hr0]
    linarith [(div_lt_iff₀ hε).mp (show 12/ε < r by linarith)]
  refine ⟨max 250000 (Real.exp (400*(r:ℝ)^4)),?_⟩
  intro y hy
  obtain ⟨hy',hx⟩ := max_le_iff.mp hy
  have hz := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hz
  exact (finite h hc hy' (by exact_mod_cast h0.le : 4 ≤ r) hz).trans hl

theorem normalized_of_floors (hc : EulerValue κ) (hγ : 0 ≤ γ)
    (hm : MassBound (fun n => Λ n) 1.4)
    (he : ∀ z, 250000 ≤ z → |E (fun n => Λ n) z (Real.log z) γ| ≤ 0.11) :
    ∀ ε : ℝ, 0 < ε → ∃ y0 : ℝ, ∀ y : ℝ, y0 ≤ y →
      |(∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1-(p:ℝ)⁻¹))*Real.log y - κ| ≤ ε :=
  normalized (γ:=γ) ⟨hγ,hm,he⟩ hc

end
end Erdos708.Mertens
