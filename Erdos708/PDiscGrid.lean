module
public import Erdos708.PDiscBase

@[expose] public section

set_option warningAsError true
namespace Erdos708.Double.PDisc
open Finset
open scoped Classical
noncomputable section

variable (clr : ℕ → Bool) (c : Bool) {s p : ℕ}

lemma av_mul (hp : p.Prime) (hlt : s < p) (n : ℕ) :
    av clr c s (p*n) ↔ av clr c s n := by
  constructor
  · intro h q hq hc hs hd
    exact h q hq hc hs (dvd_mul_of_dvd_right hd p)
  · intro h q hq hc hs hd
    rcases hq.dvd_mul.mp hd with h' | h'
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp h'
      omega
    exact h q hq hc hs h'

lemma az_mul (hp : p.Prime) (hlt : s < p) (x : ℤ) :
    az clr c s (p*x) ↔ az clr c s x := by
  have h (y : ℤ) : az clr c s y ↔ av clr c s y.natAbs := by
    simp only [az, av, Int.natCast_dvd]
  rw [h, h, Int.natAbs_mul, Int.natAbs_natCast, av_mul clr c hp hlt]

lemma cut_src (hp : p.Prime) (hlt : s < p) (N : ℕ) :
    (A clr c s p N).card + (src clr c s (N/p)).card = (src clr c s N).card := by
  have eq : (src clr c s (N/p)).card = ((src clr c s N).filter fun n => p ∣ n).card := by
    apply card_bij fun n _ => p*n
    · intro n hn
      simp only [src, mem_filter, mem_Icc] at hn ⊢
      exact ⟨⟨⟨Nat.mul_pos hp.pos hn.1.1, by
        rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hn.1.2⟩,
        (av_mul clr c hp hlt n).mpr hn.2⟩, dvd_mul_right _ _⟩
    · intro a _ b _ h
      exact Nat.mul_left_cancel hp.pos h
    · intro m hm
      simp only [src, mem_filter, mem_Icc] at hm
      obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,n,rfl⟩ := hm
      refine ⟨n, ?_, rfl⟩
      simp only [src, mem_filter, mem_Icc]
      refine ⟨⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [Nat.mul_comm])⟩, (av_mul clr c hp hlt n).mp h₃⟩
      by_contra! h
      have : n = 0 := by omega
      simp [this] at h₁
  rw [eq, Nat.add_comm]
  exact card_filter_add_card_filter_not (fun n => p ∣ n)

lemma grid (h : 0 < p) (N : ℕ) (z : ℤ) :
    ∃ w : ℤ, (∀ x : ℤ, w ≤ x → x < w + (↑(N/p) : ℤ) → z ≤ p*x ∧ p*x < z+N) ∧
      (∀ x : ℤ, z ≤ p*x → p*x < z+N → w ≤ x ∧ x ≤ w + (↑(N/p) : ℤ)) := by
  have h' : (0:ℤ) < p := by omega
  let w := (z-1)/(p:ℤ)+1
  have hw : (p:ℤ)*(w-1) ≤ z-1 := by
    rw [mul_comm, ← Int.le_ediv_iff_mul_le h']
    dsimp [w]; omega
  have hw' : z-1 < (p:ℤ)*w := by
    rw [mul_comm, ← Int.ediv_lt_iff_lt_mul h']
    dsimp [w]; omega
  rw [mul_sub, mul_one] at hw
  have hN := Int.ofNat_le.mpr (Nat.mul_div_le N p)
  have hN' := Int.ofNat_lt.mpr (Nat.lt_mul_div_succ N h)
  rw [Nat.cast_mul] at hN
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hN'
  refine ⟨w, ?_, ?_⟩
  · intro x h₁ h₂
    have ha := Int.mul_le_mul_of_nonneg_left h₁ h'.le
    have hb := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ w + (↑(N/p) : ℤ) by omega) h'.le
    rw [mul_add, mul_one, mul_add] at hb
    omega
  · intro x h₁ h₂
    constructor
    · by_contra! he
      have hh := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ w by omega) h'.le
      rw [mul_add, mul_one] at hh
      omega
    · by_contra! he
      have hh := Int.mul_le_mul_of_nonneg_left (show w + (↑(N/p) : ℤ) + 1 ≤ x by omega) h'.le
      rw [mul_add, mul_one, mul_add] at hh
      omega

lemma cut_tgt (hp : p.Prime) (hlt : s < p) (N : ℕ) (z : ℤ) :
    ∃ w, (B clr c s p z N).card + (tgt clr c s w (N/p)).card ≤ (tgt clr c s z N).card ∧
      (tgt clr c s z N).card ≤ (B clr c s p z N).card + (tgt clr c s w (N/p)).card + 1 := by
  obtain ⟨w, hl, hu⟩ := grid hp.pos N z
  let M := (tgt clr c s z N).filter fun x => (p:ℤ) ∣ x
  let X := tgt clr c s w (N/p)
  let f : ℤ → ℤ := fun x => (p:ℤ)*x
  have hf : Function.Injective f := by
    intro x y h
    exact mul_left_cancel₀ (show (p:ℤ) ≠ 0 by have := hp.pos; omega) h
  have l : X.image f ⊆ M := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simp only [X, tgt, mem_filter, mem_Ico] at hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (hl x hx.1.1 hx.1.2),
      (az_mul clr c hp hlt x).mpr hx.2⟩, dvd_mul_right _ _⟩
  have u : M ⊆ insert (f (w + (↑(N/p) : ℤ))) (X.image f) := by
    intro y hy
    simp only [M, tgt, mem_filter, mem_Ico] at hy
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,x,rfl⟩ := hy
    obtain ⟨h₄,h₅⟩ := hu x h₁ h₂
    rcases h₅.eq_or_lt with he | he
    · rw [he]; exact mem_insert_self _ _
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_Ico.mpr ⟨h₄,he⟩, (az_mul clr c hp hlt x).mp h₃⟩, rfl⟩
  have lo := card_le_card l
  have up := (card_le_card u).trans (card_insert_le _ _)
  rw [card_image_of_injective _ hf] at lo up
  have sum : M.card + (B clr c s p z N).card = (tgt clr c s z N).card :=
    card_filter_add_card_filter_not (fun x => (p:ℤ) ∣ x)
  refine ⟨w, ?_⟩
  dsimp [X] at lo up
  omega

end
end Erdos708.Double.PDisc
