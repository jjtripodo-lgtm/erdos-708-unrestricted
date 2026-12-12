module
public import Erdos708.MertensMass

@[expose] public section

set_option warningAsError true
namespace Erdos708.Mertens
open Finset FloorKernels ArithmeticFunction
open scoped Classical ArithmeticFunction
noncomputable section

structure Regular (γ : ℝ) : Prop where
  nonneg : 0 ≤ γ
  major : MassBound (fun n => Λ n) 1.4
  first : ∀ z, 250000 ≤ z → |B z - Real.log z + γ| ≤ 0.11

variable {γ y z : ℝ}

theorem Regular.estimate (h : Regular γ) (hy : 250000 ≤ y) (hz : 0 < z) :
    |mass y z - max 0 (Real.log z-Real.log y)| ≤ 4 := by
  have hp : 0 < y := by linarith
  rcases le_total y z with hl|hl
  · rw [max_eq_right (sub_nonneg.mpr (Real.log_le_log hp hl)), abs_le]
    obtain ⟨hm,hm'⟩ := mass_split h.major (by linarith : 1 ≤ y) hl
    obtain ⟨hx,hx'⟩ := abs_le.mp (h.first y hy)
    obtain ⟨hr,hr'⟩ := abs_le.mp (h.first z (hy.trans hl))
    constructor <;> linarith
  · rw [max_eq_left (sub_nonpos.mpr (Real.log_le_log hz hl)),
      mass_small (by linarith : 1 ≤ y) hz.le hl]
    norm_num

theorem Regular.charge (h : Regular γ) (hy : 250000 ≤ y) (hx : 1 ≤ Real.log y) :
    Mertens.charge (primes y) ≤ 3*Real.log y := by
  have hb : Mertens.charge (primes y) ≤ 2*B y := by
    unfold Mertens.charge B
    rw [mul_sum]
    apply le_trans (b:=∑ p ∈ primes y, 2*(Λ p/p))
    · apply sum_le_sum
      intro p hp
      have hq := listed y p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast hq.two_le
      have h3 : (0:ℝ) < p := by linarith
      have hl := Real.log_nonneg (p_pos hq).le
      rw [vonMangoldt_apply_prime hq, ← mul_div_assoc]
      rw [div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) h3]
      linarith [mul_le_mul_of_nonneg_left h2 hl]
    · apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      exact fun _ _ _ => mul_nonneg (by norm_num) (div_nonneg vonMangoldt_nonneg (by positivity))
  linarith [(abs_le.mp (h.first y hy)).2, h.nonneg]

theorem cell_product {d r : ℕ} (hz : 0 ≤ z) :
    r ∈ cells (primes y) z ∧ d ∈ cells (primes y) (z/r) ↔
    d*r ∈ cells (primes y) z := by
  simp only [cells,mem_filter,free_mul (listed y)]
  rw [Nat.mul_comm d r, ← row_prod hz]
  tauto

theorem log_convolution (y : ℝ) (hz : 0 ≤ z) :
    (∑ r ∈ cells (primes y) z, mass y (z/r) * (r:ℝ)⁻¹) =
      ∑ n ∈ cells (primes y) z, Real.log n * (n:ℝ)⁻¹ := by
  calc
    _ = ∑ p ∈ (cells (primes y) z).sigma (fun r => cells (primes y) (z/r)),
          Λ p.2 / p.2 * (p.1:ℝ)⁻¹ := by
      rw [sum_sigma]
      simp only [mass,sum_mul]
    _ = ∑ p ∈ (cells (primes y) z).sigma Nat.divisors, Λ p.2 * (p.1:ℝ)⁻¹ := by
      apply sum_bij (fun p _ => ⟨p.2*p.1,p.2⟩)
      · rintro ⟨r,d⟩ h
        have hr := (cell_product hz).mp (mem_sigma.mp h)
        exact mem_sigma.mpr ⟨hr,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,((mem_cells hz).mp hr).1.ne'⟩⟩
      · rintro ⟨r,d⟩ hr ⟨s,e⟩ _ he
        have h1 : d*r=e*s := congrArg Sigma.fst he
        have h2 : d=e := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
        subst e
        have hd : 0 < d :=
          ((mem_cells (div_nonneg hz (Nat.cast_nonneg r))).mp (mem_sigma.mp hr).2).1
        rw [Nat.mul_left_cancel hd h1]
      · rintro ⟨n,d⟩ h
        obtain ⟨hn,hd⟩ := mem_sigma.mp h
        have h0 : d ∣ n := (Nat.mem_divisors.mp hd).1
        refine ⟨⟨n/d,d⟩,mem_sigma.mpr ((cell_product hz).mpr ?_),?_⟩
        · simpa only [Nat.mul_div_cancel' h0] using hn
        · simp only [Nat.mul_div_cancel' h0]
      · rintro ⟨r,d⟩ _
        simp only [Nat.cast_mul,mul_inv,div_eq_mul_inv,mul_assoc]
    _ = _ := by
      rw [sum_sigma]
      apply sum_congr rfl
      intro n _
      change (∑ j ∈ n.divisors, Λ j * (n:ℝ)⁻¹) = Real.log n * (n:ℝ)⁻¹
      rw [← sum_mul,vonMangoldt_sum]

end
end Erdos708.Mertens
