module
public import Erdos708.HarmonicActual
public import Erdos708.FloorHarm
public import Erdos708.SlimEuler

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

namespace Block
open Erdos708.Slim Real

set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

theorem euler_range : 57721564/100000000 ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ 57721571/100000000 := by
  have he (n : ℕ) : Hn n = (_root_.harmonic n:ℝ) := by
    have he := harmonic_cast (n:ℝ)
    unfold harmonic rows at he
    rw [Nat.floor_natCast] at he
    exact he
  have b := Slim.euler_bracket (H:=Hn)
      (L:=Real.log) (γ:=Real.eulerMascheroniConstant) (by
        intro n
        rw [he,he,harmonic_succ]
        push_cast
        ring) (by
          intro n hn
          rw [he]
          have hp : 0 < n := by omega
          have hpos : (0:ℝ) < n := by exact_mod_cast hp
          have h1 := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
          rw [eulerMascheroniSeq',ite_eq_right hp.ne'] at h1
          refine ⟨h1.le,?_⟩
          have h2 := eulerMascheroniSeq_lt_eulerMascheroniConstant n
          unfold eulerMascheroniSeq at h2
          have h3 := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
          rw [Real.log_div (by positivity) hpos.ne',
            show ((n:ℝ)+1)/n-1=1/(n:ℝ) by field_simp;ring] at h3
          linarith only [h2,h3]
        ) Slim.actual_local
  have h₁ : 74854708605400000 ≤ hb 1000 ∧ hb 1000 ≤ 74854708605600000 := by decide +kernel
  have h₂ : 69077552789700000 ≤ lval 1000 1 ∧ hval 1000 1 ≤ 69077552790000000 := by decide +kernel
  have h₃ := hb_bounds 1000
  have h₄ := ln_bounds actual_series (a:=1000) (b:=1) (by decide) (by decide)

  have hl : (74854708605400000:ℝ) ≤ hb 1000 := by exact_mod_cast h₁.1
  have hr : (hb 1000:ℝ) ≤ 74854708605600000 := by exact_mod_cast h₁.2
  have hm : (69077552789700000:ℝ) ≤ lval 1000 1 := by exact_mod_cast h₂.1
  have hn : (hval 1000 1:ℝ) ≤ 69077552790000000 := by exact_mod_cast h₂.2
  simp only [S,Nat.cast_ofNat,Nat.cast_one,div_one] at h₃ h₄
  constructor <;> linarith only [b,h₃,h₄,hl,hr,hm,hn]

end Block
end
end Erdos708.FloorKernels
