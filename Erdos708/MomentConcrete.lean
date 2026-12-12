module
public import Erdos708.RampOrdered
public import Erdos708.SlimAllLog
public import Erdos708.SlimRealLog
public import Erdos708.ClockSieve
public import Erdos708.VActual
public import Erdos708.MomentRamp
public import Erdos708.MomentSeed

@[expose] public section

set_option warningAsError true

namespace Erdos708.ElementaryRamp
open Finset Erdos708.ProductClock
noncomputable section

def finiteMoment (n : ℕ) : ℝ := ∑ p ∈ under (n+1), kFactor p

theorem finiteMoment600 : finiteMoment 600 = 0 := by
  apply sum_eq_zero
  intro p hp
  have h := (mem_filter.mp hp).1
  rw [mem_range] at h
  exact ite_eq_right (by omega)

theorem finiteMoment_step (n : ℕ) :
    finiteMoment (n+1) = finiteMoment n +
      if (n+1).Prime then kFactor (n+1) else 0 := by
  unfold finiteMoment under
  rw [range_add_one]
  by_cases hp : (n+1).Prime <;> simp [filter_insert,hp,add_comm]

theorem finiteMoment_anchor :
    (41/1000:ℝ) ≤ finiteMoment limit ∧ finiteMoment limit ≤ 43/1000 := by
  have hh : allPrimes.Nodup := enum_nodup (join all_checked linked).2.1
  have hq : allPrimes.toFinset = under (limit+1) := by
    ext q
    simp only [List.mem_toFinset, exact_labels, under, mem_filter,mem_range]
    constructor <;> rintro ⟨h1,h2⟩
    · exact ⟨by omega,h1⟩
    · exact ⟨h2,by omega⟩
  have h := K_anchor
  rw [realK,← List.sum_toFinset _ hh,hq] at h
  exact h

private theorem enclosure : LogEnclosure Real.log where
  nonneg := fun _ hp ↦ Real.log_nonneg (by exact_mod_cast hp)
  lower := fun p hp _ ↦ by
    have h : (logLo p:ℝ)/scale ≤ Real.log p :=
      (Erdos708.Slim.binary_bounds Erdos708.Slim.actual_series hp).1
    simpa only [mul_comm] using (div_le_iff₀ (by norm_num [scale,Erdos708.Slim.S])).mp h
  upper := fun p hp _ ↦ by
    have h : Real.log p ≤ (logHi p:ℝ)/scale :=
      (Erdos708.Slim.binary_bounds Erdos708.Slim.actual_series hp).2
    simpa only [mul_comm] using (le_div_iff₀ (by norm_num [scale,Erdos708.Slim.S])).mp h

open Erdos708.Slim Erdos708.ProductClock.Moment
open Erdos708.FloorKernels (tail)
theorem actual_finite_clock {κ : ℝ} (hκ : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    {n : ℕ} (hn : 600 ≤ n) (hY : n+1 ≤ limit)
    (hp : (n+1).Prime) :
    Real.log (n+1:ℕ) ≤ 1/(density n/κ) ∧
      1/(density (n+1)/κ) ≤ Real.log (n+1:ℕ)+6/100 := by
  have hm := (exact_labels (n+1)).mpr ⟨hp,hY⟩
  obtain ⟨a,b,he⟩ := List.append_of_mem hm
  have h := finite_clock_bounds enclosure hκ.1 hκ.2 he (by omega)
  have h0 : realV a = density n :=
    (realV_pre he).trans (density_prod n).symm
  have h1 : realV a*vFactor (n+1) = density (n+1) := by
    rw [h0,density,ite_eq_left hp]
    have hn0 : 0 < ((n+1:ℕ):ℝ) := by positivity
    unfold vFactor
    rw [Nat.add_sub_cancel]
    push_cast at hn0 ⊢
    have hq : (n:ℝ)/((n:ℝ)+1) = 1 - 1/((n:ℝ)+1) := by field_simp;ring
    rw [hq]
    ring
  rw [h1,h0] at h
  simpa only [one_div,inv_div] using h

theorem actual_ramp {a : ℕ → ℝ} {κ γ : ℝ} (hκ : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh)
    (he : |Signed a γ 250000| ≤ 1/1000)
    (hf : -262/1000 ≤ tail Real.log 250000 - Primitive a γ 250000 ∧
      tail Real.log 250000 - Primitive a γ 250000 ≤ -259/1000) :
    RampData a κ γ finiteMoment := by
  have J : Recip.LocalLogs Real.log := fun _ ↦ actual_log_bounds
  have ht : TableLogs Real.log := fun _ _ hp hq ↦ J _ (by omega) (by omega)
  refine ⟨finiteMoment600,(start_density J.real ht hκ).2,?_,?_,?_,?_,finiteMoment_anchor,he,hf⟩
  · intro n _ _ hp
    rw [finiteMoment_step,ite_eq_right hp,add_zero]
  · intro n hn _ hp
    rw [finiteMoment_step,ite_eq_left hp,kFactor,ite_eq_left (by omega : 600 < n+1)]
  · intro n hn h hp
    exact (actual_finite_clock hκ hn h hp).1
  · intro n hn h hp
    exact (actual_finite_clock hκ hn h hp).2


end
end Erdos708.ElementaryRamp

