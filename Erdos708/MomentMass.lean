module
public import Erdos708.MomentPotential
public import Erdos708.MomentGeometric

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.PrimeTail
open Finset
noncomputable section

variable {a : ℕ → ℝ}
  (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log n.minFac else 0)
include ha

theorem small_bucket {s : Finset ℕ} {j : ℕ}
    (hs : ∀ n ∈ s, 250000 < n ∧ ¬n.Prime ∧ bucket n = j) (hj : j < 250)
    {c : ℝ} (hcap : (base j : ℝ) ≤ c*(base j-1:ℝ)) :
    ∑ n ∈ s, a n/n ≤ 65/10*(c/250000) := by
  have hp : 2 ≤ base j ∧ base j ≤ 500 := by unfold base; split <;> omega
  have hp1 : (2:ℝ) ≤ base j := by exact_mod_cast hp.1
  have hh := Real.log_le_log (show 0 < (base j:ℝ) by linarith)
    (show (base j:ℝ) ≤ 500 by exact_mod_cast hp.2)
  have hpos : 0 < (base j:ℝ)-1 := by linarith
  refine (fiber ha hs (by norm_num : (0:ℝ)<250000)
    (fun n hn _ ↦ by exact_mod_cast (hs n hn).1.le)).trans ?_
  exact mul_le_mul (hh.trans cap500) (div_le_div_of_nonneg_right
    ((div_le_iff₀ hpos).mpr hcap) (by norm_num)) (by positivity) (by norm_num)

theorem big_bucket {s : Finset ℕ} {j : ℕ}
    (hs : ∀ n ∈ s, 250000 < n ∧ ¬n.Prime ∧ bucket n = j) (hj : 250 ≤ j) :
    ∑ n ∈ s, a n/n ≤ tail (j+1)-tail j := by
  have hb : base j = 2*j+1 := ite_eq_right (by omega)
  have hp : (4:ℝ) ≤ base j := by exact_mod_cast (show 4 ≤ base j by omega)
  have hpos : 0 < (base j:ℝ) := by linarith
  refine (fiber ha hs (show 0 < (base j:ℝ)^2 by positivity) ?_).trans ?_
  · intro n hn h
    obtain ⟨h1,h2,h3⟩ := hs n hn
    obtain ⟨k,hk,hkn⟩ := power h1 h3 h h2
    rw [hkn]
    exact_mod_cast Nat.pow_le_pow_right (show 0 < base j by omega) hk
  · refine (drop hp).trans ?_
    unfold tail
    rw [hb]
    push_cast
    rw [show 2*(j:ℝ)+1-2=2*j-1 by ring,show 2*((j:ℝ)+1)-1=2*j+1 by ring]
    exact le_of_eq (by ring)

theorem nonprime_mass (M : ℕ) :
    ∑ n ∈ (Ioc 250000 M).filter (fun n ↦ ¬n.Prime), a n/n ≤ 16/1000 := by
  let s := (Ioc 250000 M).filter (fun n ↦ ¬n.Prime)
  let m := M+250
  let F := fun j ↦ ∑ n ∈ s.filter (fun n ↦ bucket n = j), a n/n
  have hs (j : ℕ) : ∀ n ∈ s.filter (fun n ↦ bucket n = j),
      250000 < n ∧ ¬n.Prime ∧ bucket n = j := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    exact ⟨(mem_Ioc.mp h3).1,h4,h2⟩
  have hm : 250 ≤ m := by unfold m;omega
  have he : ∀ n ∈ s, bucket n ∈ Ico 0 m := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    have h3 := Nat.minFac_le (show 0<n by omega)
    rw [mem_Ico]
    unfold bucket m
    split <;> omega
  have h1 : ∑ j ∈ Ico 0 5, F j ≤ 5 * (65/10*(2/250000)) := by
    calc
      _ ≤ ∑ _j ∈ Ico 0 5, (65/10*((2:ℝ)/250000)) := by
        apply sum_le_sum
        intro j hj
        apply small_bucket ha (hs j) (by obtain ⟨_,h⟩ := mem_Ico.mp hj;omega)
        have h2 : (2:ℝ) ≤ base j := by
          exact_mod_cast (show 2 ≤ base j by unfold base;split <;> omega)
        linarith
      _ = _ := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul];norm_num
  have h2 : ∑ j ∈ Ico 5 250, F j ≤ 245 * (65/10*(11/10/250000)) := by
    calc
      _ ≤ ∑ _j ∈ Ico 5 250, (65/10*((11:ℝ)/10/250000)) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨h3,h4⟩ := mem_Ico.mp hj
        apply small_bucket ha (hs j) h4
        have h5 : (11:ℝ) ≤ base j := by
          exact_mod_cast (show 11 ≤ base j by unfold base;split <;> omega)
        linarith
      _ = _ := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul];norm_num
  have h3 : ∑ j ∈ Ico 250 m, F j ≤ 85/9980 :=
    (sum_le_sum (fun j hj ↦ big_bucket ha (hs j) (mem_Ico.mp hj).1)).trans (sum_drop hm)
  rw [← sum_fiberwise_of_maps_to he]
  change ∑ j ∈ Ico 0 m, F j ≤ _
  rw [← sum_Ico_consecutive F (by decide : 0 ≤ 250) hm,
    ← sum_Ico_consecutive F (by decide : 0 ≤ 5) (by decide : 5 ≤ 250)]
  linarith only [h1,h2,h3]

end
end Erdos708.ProductClock.PrimeTail
