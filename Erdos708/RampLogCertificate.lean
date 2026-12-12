module
public import Erdos708.RampOrdered
public import Erdos708.SlimAllLog
public import Erdos708.SlimRealLog

@[expose] public section


set_option warningAsError true
namespace Erdos708.ElementaryRamp
open Finset
noncomputable section

private theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale,Erdos708.Slim.S]

theorem actual_log_scalar {p : ℕ} (hp : 0 < p) :
    (logLo p:ℝ)/scale ≤ Real.log p ∧ Real.log p ≤ (logHi p:ℝ)/scale :=
  Erdos708.Slim.binary_bounds Erdos708.Slim.actual_series hp

theorem actual_log_enclosure : LogEnclosure Real.log where
  nonneg := fun _ hp ↦ Real.log_nonneg (by exact_mod_cast hp)
  lower := fun p hp _ ↦ by
    have h := (div_le_iff₀ scale_pos).mp (actual_log_scalar (p:=p) (by omega)).1
    simpa only [mul_comm] using h
  upper := fun p hp _ ↦ by
    have h := (le_div_iff₀ scale_pos).mp (actual_log_scalar (p:=p) (by omega)).2
    simpa only [mul_comm] using h

private theorem lo_sum : (∑ j ∈ Icc 1 (1000:ℕ), logLo j / j) =
    237891790369956324 := by decide +kernel

private theorem hi_sum : (∑ j ∈ Icc 1 (1000:ℕ), ceilD (logHi j) j) =
    237891790370347264 := by decide +kernel

theorem ordinary_sum_1000 :
    23.78917903 ≤ (∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)) ∧
    (∑ n ∈ Icc 1 (1000:ℕ), Real.log n/(n:ℝ)) ≤ 23.78917904 := by
  have lower (j : ℕ) (hj : j ∈ Icc 1 1000) :
      ((logLo j/j:ℕ):ℝ) ≤ (scale:ℝ)*(Real.log j/(j:ℝ)) := by
    have hi := mem_Icc.mp hj
    have h := actual_log_enclosure.lower j hi.1 (by unfold limit; omega)
    have hh := (floor_le (logLo j) j hi.1).trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg j))
    simpa only [mul_div_assoc] using hh
  have upper (j : ℕ) (hj : j ∈ Icc 1 1000) :
      (scale:ℝ)*(Real.log j/(j:ℝ)) ≤ (ceilD (logHi j) j:ℝ) := by
    have hi := mem_Icc.mp hj
    have h := actual_log_enclosure.upper j hi.1 (by unfold limit; omega)
    have hh := (div_le_div_of_nonneg_right h (Nat.cast_nonneg j)).trans
      (ceil_ge (logHi j) j hi.1)
    simpa only [mul_div_assoc] using hh
  have lo := sum_le_sum lower
  have hi := sum_le_sum upper
  rw [← Nat.cast_sum,lo_sum,← mul_sum] at lo
  rw [← Nat.cast_sum,hi_sum,← mul_sum] at hi
  have h₁ : (237891790369956324:ℝ)/scale ≤ ∑ j ∈ Icc 1 (1000:ℕ), Real.log j/(j:ℝ) :=
    (div_le_iff₀ scale_pos).mpr (by simpa only [Nat.cast_ofNat,mul_comm] using lo)
  have h₂ : (∑ j ∈ Icc 1 (1000:ℕ), Real.log j/(j:ℝ)) ≤ (237891790370347264:ℝ)/scale :=
    (le_div_iff₀ scale_pos).mpr (by simpa only [Nat.cast_ofNat,mul_comm] using hi)
  exact ⟨(by norm_num [scale,Erdos708.Slim.S] : (23.78917903:ℝ) ≤
    (237891790369956324:ℝ)/scale).trans h₁,h₂.trans (by norm_num [scale,Erdos708.Slim.S])⟩

theorem log1000_digits : 6.9077552789 ≤ Real.log (1000:ℝ) ∧
    Real.log (1000:ℝ) ≤ 6.9077552790 := by
  have h := actual_log_scalar (p:=1000) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  have hl : logLo 1000 = 69077552789821298 := by decide +kernel
  have hu : logHi 1000 = 69077552789921298 := by decide +kernel
  rw [hl,hu] at h
  constructor
  · exact (by norm_num [scale,Erdos708.Slim.S] : (6.9077552789:ℝ) ≤
      (69077552789821298:ℝ)/scale).trans h.1
  · exact h.2.trans (by norm_num [scale,Erdos708.Slim.S])

theorem logY_digits : 12.4292161968 ≤ Real.log (250000:ℝ) ∧
    Real.log (250000:ℝ) ≤ 12.429216197 := by
  have h := actual_log_scalar (p:=250000) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  have hl : logLo 250000 = 124292161968443704 := by decide +kernel
  have hu : logHi 250000 = 124292161968623704 := by decide +kernel
  rw [hl,hu] at h
  constructor
  · exact (by norm_num [scale,Erdos708.Slim.S] : (12.4292161968:ℝ) ≤
      (124292161968443704:ℝ)/scale).trans h.1
  · exact h.2.trans (by norm_num [scale,Erdos708.Slim.S])

end
end Erdos708.ElementaryRamp
