module
public import Erdos708.FloorPrices
public import Erdos708.FloorBracket
public import Erdos708.FloorTailAtoms

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

namespace Block
open Erdos708.Slim

set_option maxHeartbeats 0
set_option maxRecDepth 100000


theorem Eplus_cert : SignedCert Real.log id (1) 1 (0.11-Real.eulerMascheroniConstant) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series eplus_good Eplus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (1:ℝ) = (↑(1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail eplus_good (by norm_num) (by norm_num)
    (Epos) (R:=0) ?_ ?_ ?_ ?_
  · intro t ht
    norm_num
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]

theorem Eminus_cert : SignedCert Real.log id (-1) 1 (-(-0.11-Real.eulerMascheroniConstant)) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series eminus_good Eminus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (-1:ℝ) = (↑(-1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail eminus_good (by norm_num) (by norm_num)
    (Eneg) (R:=0) ?_ ?_ ?_ ?_
  · intro t ht
    norm_num
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]

theorem Fplus_cert : SignedCert Real.log (second Real.log) (1) Real.eulerMascheroniConstant (-0.231-28/250000) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series fplus_good Fplus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (1:ℝ) = (↑(1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail fplus_good (by norm_num) (by norm_num)
    (Fpos actual_series real_log_laws) (R:=58/100) ?_ ?_ ?_ ?_
  · intro t ht
    have hy := abs_le.mp (harmonic_remainder ht)
    norm_num [second]
    linarith only [hy]
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]

theorem Fminus_cert : SignedCert Real.log (second Real.log) (-1) Real.eulerMascheroniConstant (-(-0.292+28/250000)) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series fminus_good Fminus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (-1:ℝ) = (↑(-1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail fminus_good (by norm_num) (by norm_num)
    (Fneg actual_series real_log_laws) (R:=58/100) ?_ ?_ ?_ ?_
  · intro t ht
    have hy := abs_le.mp (harmonic_remainder ht)
    norm_num [second]
    linarith only [hy]
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]

theorem Pplus_cert : SignedCert Real.log (fun _ => 1) (1) 0 (1.081) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series pplus_good Pplus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (1:ℝ) = (↑(1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail pplus_good (by norm_num) (by norm_num)
    (Ppos) (R:=1) ?_ ?_ ?_ ?_
  · intro t ht
    norm_num
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]

theorem Pminus_cert : SignedCert Real.log (fun _ => 1) (-1) 0 (-0.916) := by
  have hg := euler_range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := scalar_bounds actual_series pminus_good Pminus_gate
  norm_num [C] at h₁ h₂ h₃ h₄ h₅ h₆
  conv => arg 3; rw [show (-1:ℝ) = (↑(-1:ℤ):ℝ) by norm_num]
  refine to_signed real_log_laws atom_tail pminus_good (by norm_num) (by norm_num)
    (Pneg) (R:=-1) ?_ ?_ ?_ ?_
  · intro t ht
    norm_num
  · rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hg]
  · linarith only [h₃]
  norm_num [C]
  linarith only [h₄,h₅,h₆,hg]

end Block
open Block

theorem complete_floor : FloorCertificate Real.log Real.eulerMascheroniConstant where
  first := ⟨Eplus_cert,Eminus_cert⟩
  harmonic := ⟨Fplus_cert,Fminus_cert⟩
  count := ⟨Pplus_cert,Pminus_cert⟩

end
end Erdos708.FloorKernels
