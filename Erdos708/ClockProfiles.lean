module
public import Erdos708.ClockGain
public import Erdos708.SlimClockStep

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section

/-- Both compact clock profiles from analytic delay properties and
the compact table enclosures. The compensation inequalities, both
at knots and between knots, are proved, not input hypotheses. -/
theorem compact_profiles {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    (i : Bool) :
    Compact.Profiles (level g f i) (level g f (!i)) correction (leftEnd i) where
  pos := left_pos i
  g_nonneg := fun _ h ↦ (P.pos h).le
  f_nonneg := fun _ h ↦ (P.opp_pos h).le
  h_nonneg := fun _ ↦ (correction_pos _).le
  g_mono := fun _ _ h1 h2 ↦ P.mono h1 h2
  h_mono := fun _ _ h1 ↦ correction_mono h1
  local_data := by
    intro t ht
    obtain ⟨M,hM,hm,h6⟩ := gain P B ht
    refine ⟨slope g f i t,decay t,M,P.slope_pos ht,decay_nonneg _,P.right _ _ ht,
      correction_falls _,?_,fun _ _ hd hd' hu ↦ P.child ht hM hm hd hd' hu,h6⟩
    rw [slope_eq ht,mul_div_cancel₀ _ ((left_pos i).trans_le ht).ne']

/-- The same certificate also implies the original clock profiles. -/
theorem original_profiles {g f : ℝ → ℝ} (P : Delay g f) (B : GridBounds g f)
    (i : Bool) :
    Profiles (level g f i) (level g f (!i)) correction (leftEnd i) where
  pos := left_pos i
  g_nonneg := fun _ h ↦ (P.pos h).le
  f_nonneg := fun _ h ↦ (P.opp_pos (i := i) (by linarith only [h])).le
  h_nonneg := fun _ ↦ (correction_pos _).le
  g_mono := fun _ _ h1 h2 ↦ P.mono h1 h2
  h_mono := fun _ _ h1 ↦ correction_mono h1
  local_data := by
    intro t ht
    obtain ⟨M,hM,hm,h6⟩ := gain P B ht
    refine ⟨slope g f i t,decay t,M,P.slope_pos ht,decay_nonneg _,P.right _ _ ht,
      correction_falls _,?_,fun _ _ hd hd' hu ↦ P.child ht hM hm hd (by linarith) hu,?_⟩
    · rw [slope_eq ht,mul_div_cancel₀ _ ((left_pos i).trans_le ht).ne']
    · have hl : t-1-15/1000 ≤ t-1-62/10000 := by linarith
      linarith only [h6,hM,correction_mono hl,correction_pos (t-1-15/1000)]

end
end Erdos708.ProductClock
