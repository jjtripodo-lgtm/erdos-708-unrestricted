module
public import Erdos708.MomentBounds
public import Erdos708.MomentAssembly

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.FloorKernels
noncomputable section
variable {a R : ℕ → ℝ} {κ γ : ℝ}

theorem EulerData.schedule (P : EulerData a κ γ) (D : RampData a κ γ R) :
    Schedule Real.log κ (Signed a γ) (trajectory a γ R) where
  start := by rw [trajectory,ite_eq_left (by decide : 600 ≤ 250000),D.start]
  composite := by
    intro n hn hp
    rcases lt_or_ge n 250000 with h|h
    · rw [trajectory,ite_eq_left (by omega : n+1 ≤ 250000),trajectory,ite_eq_left h.le,
        D.composite n hn h hp]
    · rw [trajectory_next a γ R h,ite_eq_right hp,add_zero]
  prime := by
    intro n hn hp
    have H := D.edge P.positive hn hp
    rcases lt_or_ge n 250000 with h|h
    · have hc : 0 ≤ R n := by rw [←D.start];exact D.mono le_rfl hn h.le
      have hc' : R (n+1) ≤ 9/100 := (D.mono (n:=n+1) (by omega) (by omega) le_rfl).trans
        (by linarith only [D.anchor.2])
      rw [trajectory,ite_eq_left h.le,trajectory,ite_eq_left (show n+1 ≤ 250000 by omega)]
      exact ⟨_,H.ramp (D.low n hn h hp) (D.high n hn h hp) hc hc' (D.prime n hn h hp)⟩
    · have J := P.endpoint h hp H
      have he := trajectory_next a γ R h
      rw [ite_eq_left hp,Jump,weighted_prime P.weights hp,
        show Real.log ↑(n+1:ℕ) / ↑(n+1:ℕ) / 2 =
          Real.log ↑(n+1:ℕ) / (2*↑(n+1:ℕ)) by ring] at he
      exact ⟨_,J.assemble (P.running D h) (P.running D (h.trans n.le_succ)) he⟩
  band := by
    rintro (_|n) hn hp
    · omega
    have hn' : 600 ≤ n := by omega
    rcases lt_or_ge n 250000 with h|h
    · have h1 := D.high n hn' h hp
      have h2 : (↑(n+1:ℕ):ℝ) ≤ 250000 := by exact_mod_cast (show n+1 ≤ 250000 by omega)
      have h3 := Real.log_le_log (by positivity) h2
      exact Or.inl ⟨by linarith only [h1],by linarith only [h3,cap_real]⟩
    · exact Or.inr (P.endpoint h hp (D.edge P.positive hn' hp)).upper
end
end Erdos708.ProductClock.Moment
