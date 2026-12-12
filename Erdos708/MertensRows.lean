module
public import Erdos708.FloorBundle
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

set_option warningAsError true
namespace Erdos708.Mertens
open Finset FloorKernels
open scoped Classical
noncomputable section

def primes (y : ℝ) := (rows y).filter Nat.Prime
def free (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ P, ¬ p ∣ n
def cells (P : Finset ℕ) (z : ℝ) := (rows z).filter (free P)
def density (P : Finset ℕ) := ∏ p ∈ P, (1-(p:ℝ)⁻¹)
def charge (P : Finset ℕ) := ∑ p ∈ P, Real.log p/((p:ℝ)-1)
def H (P : Finset ℕ) (z : ℝ) := ∑ n ∈ cells P z, (n:ℝ)⁻¹
def IsList (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p

variable {P : Finset ℕ} {p n : ℕ} {x y z : ℝ}

theorem listed (y : ℝ) : IsList (primes y) :=
  fun _ h => (mem_filter.mp h).2

theorem mem_cells (hz : 0 ≤ z) : n ∈ cells P z ↔ 0 < n ∧ (n:ℝ) ≤ z ∧ free P n := by
  rw [cells,mem_filter,row_mem hz,and_assoc]

theorem cells_mono (hx : 0 ≤ x) (hy : x ≤ y) : cells P x ⊆ cells P y := by
  intro n h
  rw [mem_cells hx] at h
  exact (mem_cells (hx.trans hy)).mpr ⟨h.1,h.2.1.trans hy,h.2.2⟩

theorem cells_empty (z : ℝ) : cells ∅ z = rows z := by
  ext i
  simp [cells,free]

theorem free_one (hp : IsList P) : free P 1 := by
  intro p h
  exact (hp _ h).not_dvd_one

theorem free_prime (hp : IsList P) (hq : Nat.Prime p) (hn : p ∉ P) : free P p := by
  intro q h hq'
  exact hn (((Nat.prime_dvd_prime_iff_eq (hp q h) hq).mp hq') ▸ h)

theorem free_mul (hp : IsList P) (i j : ℕ) : free P (i*j) ↔ free P i ∧ free P j := by
  constructor
  · intro h
    exact ⟨fun q hq h1 => h q hq (dvd_mul_of_dvd_left h1 _),
      fun q hq h1 => h q hq (dvd_mul_of_dvd_right h1 _)⟩
  · rintro ⟨h1,h2⟩ q hq hd
    exact ((hp q hq).dvd_mul.mp hd).elim (h1 q hq) (h2 q hq)

theorem free_cut (hy : 1 ≤ y) {n : ℕ} (hn : 0 < n) (hn' : (n:ℝ) ≤ y)
    (hf : free (primes y) n) : n = 1 := by
  by_contra h0
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h0
  have hny : (p:ℝ) ≤ y := (by exact_mod_cast Nat.le_of_dvd hn hd : (p:ℝ) ≤ n).trans hn'
  exact hf p (mem_filter.mpr ⟨(row_mem (zero_le_one.trans hy)).mpr ⟨hp.pos,hny⟩,hp⟩) hd

theorem weighted_strip (hp : IsList P) (hq : Nat.Prime p) (hn : p ∉ P)
    (hz : 0 ≤ z) (f : ℕ → ℝ) :
    (∑ n ∈ cells P z, f n) = (∑ n ∈ cells (insert p P) z, f n) +
      ∑ m ∈ cells P (z/p), f (p*m) := by
  have hs : (cells P z).filter (fun n => ¬p ∣ n) = cells (insert p P) z := by
    ext i
    simp only [cells,mem_filter,free,mem_insert]
    grind
  have ht : (∑ m ∈ cells P (z/p), f (p*m)) = ∑ n ∈ (cells P z).filter (p ∣ ·), f n := by
    have hm (m : ℕ) : m ∈ cells P (z/p) ↔ p*m ∈ cells P z := by
      rw [mem_cells (div_nonneg hz (Nat.cast_nonneg _)), mem_cells hz,
        free_mul hp, Nat.cast_mul, and_iff_right (free_prime hp hq hn)]
      have hpr : (0:ℝ) < p := by exact_mod_cast hq.pos
      rw [le_div_iff₀ hpr,mul_comm (m:ℝ)]
      exact and_congr (by simp [Nat.mul_pos_iff_of_pos_left hq.pos]) Iff.rfl
    apply sum_bij (fun m _ => p*m)
    · exact fun m h => mem_filter.mpr ⟨(hm m).mp h,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ he => Nat.mul_left_cancel hq.pos he
    · intro n h
      obtain ⟨h',⟨m,rfl⟩⟩ := mem_filter.mp h
      exact ⟨m,(hm m).mpr h',rfl⟩
    · exact fun _ _ => rfl
  rw [ht, ← hs, add_comm, sum_filter_add_sum_filter_not]

theorem H_strip (hp : IsList P) (hq : Nat.Prime p) (hn : p ∉ P) (hz : 0 ≤ z) :
    H P z = H (insert p P) z + (p:ℝ)⁻¹ * H P (z/p) := by
  unfold H
  rw [weighted_strip hp hq hn hz, mul_sum]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [Nat.cast_mul,mul_inv]

theorem H_mono (hx : 0 ≤ x) (hy : x ≤ y) : H P x ≤ H P y :=
  sum_le_sum_of_subset_of_nonneg (cells_mono hx hy) (fun _ _ _ => by positivity)

theorem H_step (hp : IsList P) (hq : Nat.Prime p) (hn : p ∉ P) (hz : 0 ≤ z) :
    (1-(p:ℝ)⁻¹)*H P z ≤ H (insert p P) z := by
  have hm : H P (z/p) ≤ H P z := H_mono (by positivity)
    (div_le_self hz (by exact_mod_cast hq.one_le))
  linarith [H_strip hp hq hn hz,mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)]

theorem p_pos (hq : Nat.Prime p) : (1:ℝ) < p := by exact_mod_cast hq.one_lt
theorem factor_pos (hq : Nat.Prime p) : 0 ≤ 1-(p:ℝ)⁻¹ :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (p_pos hq).le)

theorem density_range (hp : IsList P) : 0 ≤ density P ∧ density P ≤ 1 := by
  constructor
  · exact prod_nonneg (fun p h => factor_pos (hp p h))
  · exact prod_le_one₀ (fun p h => factor_pos (hp p h))
      (fun _ _ => sub_le_self _ (by positivity))

theorem H_floor (hp : IsList P) (hz : 0 ≤ z) : density P * H ∅ z ≤ H P z := by
  induction P using Finset.induction_on with
  | empty => simp [density]
  | @insert p P hn ih =>
    have hq := hp p (mem_insert_self _ _)
    have hl : IsList P := fun _ h => hp _ (mem_insert_of_mem h)
    rw [density,prod_insert hn,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hl) (factor_pos hq)).trans (H_step hl hq hn hz)

end
end Erdos708.Mertens
