module
public import Erdos708.RampPageSound

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 900000
namespace Erdos708.ElementaryRamp
open Finset FloorKernels ArithmeticFunction
noncomputable section

theorem stamp_integral {f : ℕ → ℕ → ℝ} (w : ℕ → ℝ)
    (hw : ∀ p q : ℕ, f p q = scale * (Real.log p * w q)) :
    (∑ p ∈ primeList limit, total f p 1 18) =
      scale * (∑ m ∈ Icc 1 limit, vonMangoldt m * w m) := by
  rw [bounded_stamps (le_refl limit) (by decide) w,mul_sum]
  refine sum_congr rfl ?_
  intro p _
  have he : Ico 1 (1+18) = Icc (1:ℕ) 18 := by ext; simp only [mem_Ico,mem_Icc]; omega
  rw [total,he,mul_sum]
  refine sum_congr rfl ?_
  intro e _
  split
  · exact hw _ _
  rw [mul_zero]

theorem ramp_stamps (h : StampLogs) {xs : List ℕ} {s : RawState}
    (ok : enumerationPage 1 xs = true)
    (hend : endAt 1 xs = 249989) (hs : (numericalPage initial xs).1 = s) :
    (s.rlo:ℝ) ≤ scale * (∑ m ∈ Icc 1 limit, vonMangoldt m / m) ∧
    scale * (∑ m ∈ Icc 1 limit, vonMangoldt m / m) ≤ s.rhi ∧
    (s.dlo:ℝ) ≤ scale * (∑ m ∈ Icc 1 limit, vonMangoldt m / m *
      (Real.log limit - Real.log m)) ∧
    scale * (∑ m ∈ Icc 1 limit, vonMangoldt m / m *
      (Real.log limit - Real.log m)) ≤ s.dhi := by
  have hr := stamp_integral (f:=massR) (fun q ↦ 1/q)
    (by intro p q; unfold massR; ring)
  have hd := stamp_integral (f:=massD) (fun q ↦ (1/q) * (Real.log limit - Real.log q))
    (by intro p q; unfold massD massR; ring)
  have hc := page_complete h ok hend hs
  rw [hr,hd] at hc
  simpa only [Stamps,initial,Nat.cast_zero,zero_add,←mul_assoc,←mul_div_assoc,mul_one] using hc


end
end Erdos708.ElementaryRamp

