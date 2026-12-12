module
public import Erdos708.FloorFront

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

namespace Block
open Erdos708.Slim Erdos708.ProductClock
def Hn (n : ℕ) := ∑ i ∈ Icc 1 n, (1:ℝ)/i

theorem hb_bounds (n : ℕ) :
    (hb n:ℝ) ≤ S*Hn n ∧ S*Hn n ≤ (hb n:ℝ)+n := by
  induction n with
  | zero => simp [hb,nsum,Hn]
  | succ n ih =>
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    have hs : Hn (n+1) = Hn n+1/((n:ℝ)+1) := by
      unfold Hn
      rw [he,sum_insert (by simp),Nat.cast_succ,add_comm]
    have hp : (0:ℝ)<n+1 := by positivity
    have ha : (↑(S/(n+1):ℕ):ℝ)*((n:ℝ)+1) ≤ S := by exact_mod_cast Nat.div_mul_le_self S (n+1)
    have hb' : (S:ℝ) ≤ (↑(S/(n+1):ℕ)+1:ℝ)*((n:ℝ)+1) := by
      have hh := Nat.lt_mul_div_succ S (show 0<n+1 by omega)
      rw [Nat.mul_comm] at hh
      exact_mod_cast hh.le
    have hx := (le_div_iff₀ hp).mpr ha
    have hy := (div_le_iff₀ hp).mpr hb'
    rw [hs,show hb (n+1) = hb n + S/(n+1) by rfl,Nat.cast_add,Nat.cast_succ,mul_add,mul_one_div]
    constructor <;> linarith

theorem ln_bounds {g : ℝ → ℝ} (h : LogSeries g) {a b : ℕ}
    (ha : 0<a) (hb' : 0<b) :
    (lval a b:ℝ) ≤ S*g ((a:ℝ)/b) ∧ S*g ((a:ℝ)/b) ≤ hval a b := by
  have h₁ := binary_bounds h ha
  have h₂ := binary_bounds h hb'
  have hu := (div_le_iff₀ Spos).mp h₁.1
  have hv := (div_le_iff₀ Spos).mp h₂.1
  have hm := (le_div_iff₀ Spos).mp h₁.2
  have hn := (le_div_iff₀ Spos).mp h₂.2
  rw [h.div (by exact_mod_cast ha) (by exact_mod_cast hb')]
  unfold lval hval
  push_cast
  constructor <;> linarith

theorem hcell {j : ℕ} {t : ℝ} (ha : (j:ℝ) ≤ 2*t) (hb' : 2*t < j+1) :
    harmonic t = Hn (j/2) := by
  have he := index (d := 2) (by decide) ha hb'
  norm_num at he
  unfold harmonic rows
  rw [he]; rfl

theorem hsupport {g : ℝ → ℝ} (h : LogLaws g) {j : ℕ} (hj : 2 ≤ j)
    {z : ℝ} (hz : (j:ℝ) ≤ 2*z) : Hn (j/2)-g z ≤ 1 := by
  have hn : 1 ≤ j/2 := by omega
  have hle : (↑(j/2:ℕ):ℝ)*2 ≤ j := by exact_mod_cast Nat.div_mul_le_self j 2
  have hpos : (0:ℝ)<(j/2:ℕ) := by exact_mod_cast hn
  unfold Hn
  linarith only [harmonic_nat g h _ hn,h.mono hpos (show (↑(j/2:ℕ):ℝ) ≤ z by linarith)]

set_option maxHeartbeats 800000 in
theorem fm_end {g : ℝ → ℝ} (h : LogSeries g) {i n : ℕ} (hi : 0 < i)
    {a b : ℤ} (he : (S:ℤ)*(2*a*i+b)+C*i*i*(hval i 2-(hb n:ℤ)) ≤ 0) :
    -qH g (Hn n) (i/2) + ((a:ℝ)/C)*(i/2)+(b:ℝ)/(4*C) ≤ 0 := by
  have hs := Spos
  have hc := Cpos
  have hy := (ln_bounds h hi (show 0<2 by decide)).2
  norm_num at hy
  have ht : S*(g (i/2)-Hn n) ≤ (hval i 2:ℝ)-hb n := by
    linarith [ (hb_bounds n).1 ]
  have hv : (S:ℝ)*(2*a*i+b)+C*i*i*((hval i 2:ℝ)-(hb n:ℝ)) ≤ 0 := by exact_mod_cast he
  have hl := mul_le_mul_of_nonneg_left ht (show (0:ℝ)≤C*i*i by positivity)
  unfold qH
  have kk : (S:ℝ)* (2*(a:ℝ)*i+b+C*i*i*(g (i/2)-Hn n)) ≤ 0 := by linarith only [hv,hl]
  have hk := nonpos_of_mul_nonpos_right kk hs
  field_simp
  linarith only [hk]

theorem Fneg {g : ℝ → ℝ} (h : LogSeries g) (hl : LogLaws g) :
    Front Fminus (second g) (-1) 1000000 := by
  apply front fminus_good
  intro j hj hu t _ ha hb'
  have hx := (six j hj hu).2.2.2.2.1
  simp only [fm,Bool.and_eq_true,decide_eq_true_eq] at hx
  have he := Endpoints.secondMinus (A := ((A Fminus j-1000000:ℤ):ℝ)/C)
    (B := (B Fminus j:ℝ)/(4*C)) (a := j/2) (b := ((j+1:ℕ):ℝ)/2)
    hl (t := t) (by linarith) (by push_cast;linarith)
    (by have : (0:ℝ) < j := by exact_mod_cast (show 0<j by omega)
        positivity) (hsupport hl hj ha)
    ⟨fm_end h (by omega : 0<j) hx.1, fm_end h (by omega : 0<j+1) hx.2⟩
  simpa only [second,hcell ha hb',qH,Int.cast_neg,Int.cast_one,neg_neg,neg_mul,one_mul,sq,mul_assoc] using he

set_option maxHeartbeats 1600000 in
theorem fp_end {g : ℝ → ℝ} (h : LogSeries g) {i n z : ℕ} (hz : 0 < z)
    (hi : z ≤ i*den)
    {a b : ℤ} (he : (S:ℤ)*((den:ℤ)^2*(2*a*i+b)+4*C*z*z-2*C*z*i*den)+
      4*C*z*((i:ℤ)*den-z)*((hb n : ℤ)+n-lval z den) ≤ 0) :
    qSlope g (Hn n) (z/den)*(i/2)+ qBias g (Hn n) (z/den) +
      ((a:ℝ)/C)*(i/2)+(b:ℝ)/(4*C) ≤ 0 := by
  have hs := Spos
  have hc := Cpos
  have hd : (0:ℝ)<den := by norm_num [den]
  have hy := (ln_bounds h hz (show 0<den by decide)).1
  have ht : S*(Hn n-g (z/den)) ≤ (hb n:ℝ)+n-(lval z den:ℝ) := by
    linarith [ (hb_bounds n).2 ]
  have hv : (S:ℝ)*((den:ℝ)^2*(2*a*i+b)+4*C*z*z-2*C*z*i*den)+
      4*C*z*((i:ℝ)*den-z)*((hb n:ℝ)+n-lval z den) ≤ 0 := by exact_mod_cast he
  have hz' : (z:ℝ) ≤ i*den := by exact_mod_cast hi
  have hl := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (by positivity : (0:ℝ) ≤ 4*C*z) (sub_nonneg.mpr hz'))
  have kk : (S:ℝ)* ((den:ℝ)^2*(2*a*i+b)+4*C*z*z-2*C*z*i*den+
      4*C*z*((i:ℝ)*den-z)*(Hn n-g (z/den))) ≤ 0 := by linarith only [hv,hl]
  have hk := nonpos_of_mul_nonpos_right kk hs
  unfold qSlope qBias
  field_simp
  linarith only [hk]

set_option maxHeartbeats 1000000 in
theorem Fpos {g : ℝ → ℝ} (h : LogSeries g) (hl : LogLaws g) :
    Front Fplus (second g) 1 8650000000 := by
  apply front fplus_good
  intro j hj hu t ht ha hb'
  have hx := (six j hj hu).2.2.2.2.2
  simp only [fp,ends,Bool.and_eq_true,decide_eq_true_eq] at hx
  let z := ZFplus[j]?.getD 0
  have hz : j*den ≤ 2*z := hx.1.1
  have hy : 2*z ≤ (j+1)*den := hx.1.2
  have hz' : (j:ℝ) * den ≤ 2*z := by exact_mod_cast hz
  have hp : 0<z := by unfold den at hz; omega
  have hd : (0:ℝ)<den := by norm_num [den]
  have h₁ : z ≤ j*den := by unfold den at *; omega
  have h₂ : z ≤ (j+1)*den := by omega
  have he := Endpoints.secondPlus (A := ((-A Fplus j-8650000000:ℤ):ℝ)/C)
    (B := ((-B Fplus j:ℤ):ℝ)/(4*C)) (a := j/2) (b := ((j+1:ℕ):ℝ)/2)
    hl (t := t) (z := (z:ℝ)/den) (by linarith) (by push_cast;linarith)
    (by linarith) (by positivity) (hsupport hl hj (by rw [← mul_div_assoc]; exact (le_div_iff₀ hd).mpr hz'))
    ⟨fp_end h hp h₁ hx.2.1, fp_end h hp h₂ hx.2.2⟩
  simpa only [second,hcell ha hb',qH,Int.cast_neg,Int.cast_one,neg_neg,neg_mul,one_mul,sq,mul_assoc] using he

end Block
end
end Erdos708.FloorKernels
