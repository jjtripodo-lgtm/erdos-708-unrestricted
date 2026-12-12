module
public import Erdos708.ClockSieve

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset
open scoped Classical
noncomputable section

theorem count_two (t T : ℝ) :
    count 2 t T = (Ico ⌈(t-1)/2⌉ ⌈(t+T-1)/2⌉).card := by
  symm
  apply card_bij (fun x _ ↦ 2*x+1)
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
    have hl := Int.ceil_le.mp h₁
    have hu := Int.lt_ceil.mp h₂
    change 2*x+1 ∈ sift 2 t T
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Int.ceil_le.mpr ?_,Int.lt_ceil.mpr ?_⟩,?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
    intro q hq ht
    have he : q = 2 := le_antisymm ht hq.two_le
    subst q
    omega
  · intro x _ y _ he
    change 2*x+1 = 2*y+1 at he
    omega
  · intro y hy
    obtain ⟨hm,hn⟩ := mem_filter.mp hy
    have hn' := hn 2 Nat.prime_two le_rfl
    obtain ⟨x,rfl⟩ : ∃ x : ℤ, y = 2*x+1 := ⟨y/2,by omega⟩
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
    have hl := Int.ceil_le.mp h₁
    have hu := Int.lt_ceil.mp h₂
    push_cast at hl hu
    exact ⟨x,mem_Ico.mpr ⟨Int.ceil_le.mpr (by linarith),Int.lt_ceil.mpr (by linarith)⟩,rfl⟩

theorem density_two : density 2 = 1/2 := by
  norm_num [density,Nat.not_prime_one,Nat.prime_two]

theorem initial_error (t T : ℝ) (hT : 0 < T) :
    error (density 2) 2 t T ≤ 1/T ∧ -error (density 2) 2 t T ≤ 1/T := by
  have hle := Int.ceil_mono (show (t-1)/2 ≤ (t+T-1)/2 by linarith)
  have hcast : (count 2 t T:ℝ) = (⌈(t+T-1)/2⌉:ℝ) - (⌈(t-1)/2⌉:ℝ) := by
    rw [count_two,Int.card_Ico,←Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg
      (sub_nonneg.mpr hle),Int.cast_sub]
  obtain ⟨ha,hb⟩ := Int.ceil_eq_iff.mp (rfl : ⌈(t-1)/2⌉ = ⌈(t-1)/2⌉)
  obtain ⟨hc,hd⟩ := Int.ceil_eq_iff.mp (rfl : ⌈(t+T-1)/2⌉ = ⌈(t+T-1)/2⌉)
  unfold error
  rw [hcast,density_two]
  constructor <;> field_simp <;> linarith

end
end Erdos708.ProductClock
