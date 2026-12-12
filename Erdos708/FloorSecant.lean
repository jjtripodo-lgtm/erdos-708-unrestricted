module
public import Erdos708.FloorLP

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

structure LogLaws (g : ℝ → ℝ) : Prop where
  one : g 1 = 0
  mono : ∀ {x y}, 0 < x → x ≤ y → g x ≤ g y
  tangent : ∀ {x y}, 0 < x → 0 < y → x * (g y - g x) ≤ y - x
  ratio : ∀ {x y}, 0 < x → 0 < y → g (x/y) = g x - g y

def U (g : ℝ → ℝ) (t : ℝ) := t * (g t - 1)
def V (g : ℝ → ℝ) (t : ℝ) := t^2 * (g t/2-3/4)
def Ld (g : ℝ → ℝ) (n : ℕ) := ∑ j ∈ Icc 1 n, g j
def Jd (g : ℝ → ℝ) (n : ℕ) (y : ℝ) := ∑ j ∈ Icc 1 n, g j * (y-j)
namespace LogLaws
variable {g : ℝ → ℝ} (h : LogLaws g) {x y X : ℝ}
include h

theorem secant (hx : 0 < x) (hy : 0 < y) :
    (y-x)*g x ≤ U g y-U g x ∧ U g y-U g x ≤ (y-x)*g y := by
  unfold U
  constructor <;> linarith only [h.tangent hx hy, h.tangent hy hx]

theorem quad (hx : 1 ≤ x) (hy : x ≤ y) (hz : y-x ≤ 1) (hX : y ≤ X) (hX' : 1/2 ≤ g X) :
    (y-x)*(U g x + 1 + g x) - (y-x)*(1+g X) ≤ V g y-V g x ∧
      V g y-V g x ≤ (y-x)*(U g x+1+g X) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < y := by linarith
  have h2 : 0 ≤ y-x := by linarith
  have hxg : 0 ≤ g x := by linarith only [h.one, h.mono zero_lt_one hx]
  have hxy := h.mono h0 hy
  have hyX := h.mono h1 hX
  have hraw : (y-x)*U g x + (y-x)^2*(g x/2-1/4) ≤ V g y - V g x ∧
      V g y - V g x ≤ (y-x)*U g y + (y-x)^2*(1/4-g y/2) := by
    unfold U V
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (h.tangent h1 h0) h1.le]
    · linarith only [mul_le_mul_of_nonneg_left (h.tangent h0 h1) h0.le]
  constructor
  · apply le_trans _ hraw.1
    rw [sq]
    by_cases hc : 1/2 ≤ g x
    · linarith only [mul_le_mul_of_nonneg_left (hxy.trans hyX) h2,
        mul_nonneg (mul_nonneg h2 h2) (show 0 ≤ g x/2-1/4 by linarith)]
    have hc' : g x/2-1/4 ≤ 0 := by linarith
    have ht : g x-g X ≤ (y-x)*(g x/2-1/4) := by
      apply le_trans _ (mul_le_mul_of_nonpos_right hz hc')
      linarith
    linarith only [mul_le_mul_of_nonneg_left ht h2]
  apply hraw.2.trans
  have hu : U g y-U g x ≤ g X :=
    (h.secant h0 h1).2.trans ((mul_le_of_le_one_left (hxg.trans hxy) hz).trans hyX)
  have hb : (y-x)*(1/4-g y/2) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left (show 1/4-g y/2 ≤ 1 by linarith) h2)
    linarith
  linarith only [mul_le_mul_of_nonneg_left hu h2, mul_le_mul_of_nonneg_left hb h2]

theorem linear_nat (n : ℕ) (hn : 1 ≤ n) :
    U g n ≤ Ld g n ∧ Ld g n ≤ U g n+1+g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n=0
    · subst n
      norm_num [Ld,U,h.one]
    have hpos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn'
    obtain ⟨hl,hu⟩ := h.secant hpos (show 0 < (n:ℝ)+1 by linarith)
    obtain ⟨il,iu⟩ := ih (by omega)
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    unfold Ld at *
    rw [he, sum_insert (by simp), Nat.cast_succ]
    constructor <;> linarith

omit h in
theorem Jd_change (g : ℝ → ℝ) (n : ℕ) (y : ℝ) :
    Jd g n y = Jd g n n + (y-n)*Ld g n := by
  unfold Jd Ld
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem step (hX : 1/2 ≤ g X) (n : ℕ) (hn : 1 ≤ n) (hny : (n:ℝ) ≤ y)
    (hy : y ≤ X) (hz : y-(n:ℝ) ≤ 1)
    (ih : |Jd g n n - V g n| ≤ n*(1+g X)) :
    |Jd g n y - V g y| ≤ y*(1+g X) := by
  obtain ⟨ha,hb⟩ := abs_le.mp ih
  obtain ⟨hc,hd⟩ := h.quad (by exact_mod_cast hn : (1:ℝ)≤n) hny hz hy hX
  obtain ⟨he,hf⟩ := h.linear_nat n hn
  have hg := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hny)
  have hh := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hny)
  rw [Jd_change]
  apply abs_le.mpr
  constructor <;> linarith

theorem quad_nat (hX : 1/2 ≤ g X) (n : ℕ) (hn : 1 ≤ n) (hnX : (n:ℝ) ≤ X) :
    |Jd g n n - V g n| ≤ n*(1+g X) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n=0
    · subst n
      norm_num [Jd,V,h.one]
      linarith
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have hj : Jd g (n+1) ↑(n+1) = Jd g n ↑(n+1) := by
      unfold Jd
      rw [he,sum_insert (by simp)]
      simp
    rw [hj]
    rw [Nat.cast_succ] at hnX ⊢
    exact h.step hX n (by omega) (by linarith) hnX (by linarith) (ih (by omega) (by linarith))

theorem est (hX : 1/2 ≤ g X) (hy : 0 < y) (hyX : y ≤ X) :
    |L (fun n => g n) y - U g y| ≤ 1+g X ∧
    |Jd g ⌊y⌋₊ y - V g y| ≤ y*(1+g X) := by
  by_cases hsmall : y < 1
  · have he : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hsmall
    have hgy := h.mono hy hsmall.le
    have ht := h.tangent hy zero_lt_one
    rw [h.one] at ht hgy
    have hp := mul_le_mul_of_nonneg_left hgy hy.le
    have hu := mul_le_mul_of_nonneg_left ht hy.le
    have hv := mul_le_mul_of_nonneg_left hX hy.le
    have hw := mul_le_mul_of_nonneg_left hp hy.le
    simp only [L,rows,he,Jd, U,V, Finset.Icc_eq_empty_of_lt (show 0 < (1:ℕ) by decide),sum_empty]
    constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith
  have hn : 1 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy.le).mpr (by simpa using le_of_not_gt hsmall)
  have hx : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy.le
  have h1 : (1:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast hn
  have hz : y-(⌊y⌋₊:ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one y]
  refine ⟨?_, h.step hX _ hn hx hyX hz (h.quad_nat hX _ hn (hx.trans hyX))⟩
  change |Ld g ⌊y⌋₊ - U g y| ≤ _
  have hpos : (0:ℝ) < ⌊y⌋₊ := by linarith
  obtain ⟨a,b⟩ := h.secant hpos hy
  obtain ⟨d,e⟩ := h.linear_nat ⌊y⌋₊ hn
  have f := h.mono hpos hx
  have l := h.mono hy hyX
  have m := h.mono zero_lt_one h1
  have hb := mul_le_of_le_one_left (show 0 ≤ g y by linarith [h.one]) hz
  have ha := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ g ⌊y⌋₊ by linarith [h.one])
  apply abs_le.mpr
  constructor <;> linarith

end LogLaws
end
end Erdos708.FloorKernels
set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


theorem J_eq (g : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    J (fun n => g n) x = Jd g ⌊x⌋₊ x / x := by
  unfold J Jd rows
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro n _
  field_simp

theorem factorial_bound {g : ℝ → ℝ} (h : LogLaws g)
    (hY : g 250000 ≤ 13) {X : ℝ} (hx : 250000 ≤ X) :
    FactorialControl (fun n => g n) g X (g X) (14/250000) := by
  have hx' : 0 < X := by linarith
  have hX : 1/2 ≤ g X := by
    have hm := h.mono (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ X by linarith)
    linarith [h.tangent (by norm_num : (0:ℝ)<2) zero_lt_one,h.one]
  have hbound : 1+g X ≤ X*(14/250000) := by
    linarith [h.tangent (by norm_num : (0:ℝ)<250000) hx']
  constructor
  · intro k hk
    have hk' : 0 < k := by linarith
    have hu := (h.est hX (div_pos hx' hk') (div_le_self hx'.le hk)).1
    rw [show (g X-g k-1)/k = U g (X/k)/X by
      unfold U; rw [h.ratio hx' hk']; field_simp]
    rw [← sub_div,abs_div,abs_of_pos hx']
    apply (div_le_iff₀ hx').mpr
    exact hu.trans (by rwa [mul_comm])
  intro k hk
  have hk' : 0 < k := by linarith
  have hy := div_pos hx' hk'
  have hu := (h.est hX hy (div_le_self hx'.le hk)).2
  rw [show ((g X-g k)/2-3/4)/k = V g (X/k)/(X/k)/X by
    unfold V; rw [h.ratio hx' hk']; field_simp]
  rw [J_eq g hy, ← sub_div, ← sub_div,abs_div,abs_div,abs_of_pos hx',abs_of_pos hy]
  apply (div_le_iff₀ hx').mpr
  apply (div_le_iff₀ hy).mpr
  exact hu.trans (by rw [mul_comm, mul_comm (14/250000:ℝ)]; exact mul_le_mul_of_nonneg_right hbound hy.le)

end
end Erdos708.FloorKernels
