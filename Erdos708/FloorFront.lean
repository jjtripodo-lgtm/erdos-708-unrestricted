module
public import Erdos708.FloorPages

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

namespace Block

theorem Cpos : 0 < (C:ℝ) := by norm_num [C]

def Front (D : List Row) (f : ℝ → ℝ) (s e : ℤ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → t ≤ 300 → s*(f t - value D t) ≤ (e:ℝ)/C

theorem front {D : List Row} {f : ℝ → ℝ} {s e : ℤ}
    (hd : good D)
    (h : ∀ (j : ℕ), 2 ≤ j → j ≤ 600 →
      ∀ t : ℝ, 1 ≤ t → (j:ℝ) ≤ 2*t → 2*t < j+1 →
      s*(t*f t) + (((-s*A D j-e:ℤ):ℝ)/C)*t + ((-s*B D j:ℤ):ℝ)/(4*C) ≤ 0) :
    Front D f s e := by
  intro t ht ht'
  let j := ⌊2*t⌋₊
  have h0 : 0 < t := by linarith
  have ha : (j:ℝ) ≤ 2*t := Nat.floor_le (by linarith)
  have hb : 2*t < j+1 := Nat.lt_floor_add_one _
  have hlo : 2 ≤ j := (Nat.le_floor_iff (by linarith : 0 ≤ 2*t)).mpr (by norm_num; linarith)
  have hhi : j ≤ 600 := by exact_mod_cast (show (j:ℝ) ≤ 600 by linarith)
  have hq := h j hlo hhi t ht ha hb
  have hf := frame hd h0 ha hb
  have hc := Cpos
  push_cast at hq
  field_simp at hq
  apply (mul_le_mul_iff_of_pos_left (show (0:ℝ)<4*C*t by positivity)).mp
  rw [show 4*(C:ℝ)*t*(e/C)=4*t*e by field_simp]
  linarith only [hq,congrArg (fun z : ℝ => (s:ℝ)*z) hf]

theorem ep_cell {a b : ℤ} {j : ℕ}
    (he : ends j (fun i => C*i*i + 2*a*i + b) = true)
    {t : ℝ} (ha : (j:ℝ) ≤ 2*t) (hb : 2*t < j+1) :
    t^2 + ((a:ℝ)/C)*t + (b:ℝ)/(4*C) ≤ 0 := by
  have hc := Cpos
  have e (i : ℕ) (hi : (C:ℤ)*i*i+2*a*i+b ≤ 0) :
      ((i:ℝ)/2)^2 + ((a:ℝ)/C)*(i/2)+(b:ℝ)/(4*C) ≤ 0 := by
    have hh : (C:ℝ)*(i:ℝ)*i+2*a*i+b ≤ 0 := by exact_mod_cast hi
    field_simp
    linarith
  simp only [ends,Bool.and_eq_true,decide_eq_true_eq] at he
  exact Endpoints.firstPlus (a := j/2) (b := ((j+1:ℕ):ℝ)/2) (by linarith)
    (by push_cast; linarith) ⟨e j he.1,e (j+1) he.2⟩

theorem pe_cell {a b s : ℤ} {j : ℕ}
    (he : ends j (fun i => 2*(a+s*C)*i + b) = true)
    {t : ℝ} (ha : (j:ℝ) ≤ 2*t) (hb : 2*t < j+1) :
    s*(t*1) + ((a:ℝ)/C)*t + (b:ℝ)/(4*C) ≤ 0 := by
  have hc := Cpos
  have e (i : ℕ) (hi : 2*(a+s*C)*i+b ≤ 0) :
      ((s:ℝ)+(a:ℝ)/C)*(i/2)+(b:ℝ)/(4*C) ≤ 0 := by
    have hh : 2*((a:ℝ)+(s:ℝ)*C)*(i:ℝ)+b ≤ 0 := by exact_mod_cast hi
    field_simp
    linarith
  simp only [ends,Bool.and_eq_true,decide_eq_true_eq] at he
  rw [mul_one,← add_mul]
  exact Endpoints.count (a := j/2) (b := ((j+1:ℕ):ℝ)/2) (by linarith)
    (by push_cast; linarith) ⟨e j he.1,e (j+1) he.2⟩

theorem em_cell {a b : ℤ} {z j : ℕ}
    (he : ends j (fun i => ((den:ℤ)^2)*(2*a*i+b)+4*C*z*(z-i*den)) = true)
    {t : ℝ} (ha : (j:ℝ) ≤ 2*t) (hb : 2*t < j+1) :
    -(t^2) + ((a:ℝ)/C)*t + (b:ℝ)/(4*C) ≤ 0 := by
  have hc := Cpos
  have hd : (0:ℝ)<den := by norm_num [den]
  have e (i : ℕ) (hi : (den:ℤ)^2*(2*a*i+b)+4*C*z*(z-(i:ℤ)*den) ≤ 0) :
      -2*((z:ℝ)/den)*(i/2)+((z:ℝ)/den)^2+((a:ℝ)/C)*(i/2)+(b:ℝ)/(4*C) ≤ 0 := by
    have hh : (den:ℝ)^2*(2*a*i+b)+4*C*z*((z:ℝ)-i*den) ≤ 0 := by exact_mod_cast hi
    field_simp
    linarith
  simp only [ends,Bool.and_eq_true,decide_eq_true_eq] at he
  exact Endpoints.firstMinus (z := (z:ℝ)/den) (a := j/2) (b := ((j+1:ℕ):ℝ)/2) (by linarith)
    (by push_cast; linarith) ⟨e j he.1,e (j+1) he.2⟩

theorem six (j : ℕ) (hj : 2 ≤ j) (hu : j ≤ 600) :
    ep j = true ∧ em j = true ∧ pp j = true ∧ pm j = true ∧ fm j = true ∧ fp j = true := by
  have h := check_all j hj hu
  simp only [check6,Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem good_of {D : List Row} (h : D.all (fun r => decide (2 ≤ r.denom)) = true) :
    good D := by
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)
theorem eplus_good : good Eplus := good_of (by decide +kernel)
theorem eminus_good : good Eminus := good_of (by decide +kernel)
theorem pplus_good : good Pplus := good_of (by decide +kernel)
theorem pminus_good : good Pminus := good_of (by decide +kernel)
theorem fplus_good : good Fplus := good_of (by decide +kernel)
theorem fminus_good : good Fminus := good_of (by decide +kernel)

theorem Epos : Front Eplus id 1 1000000 := by
  apply front eplus_good
  intro j hj hu t _ ha hb
  have he := ep_cell (a := -A Eplus j - 1000000) (b := -B Eplus j) (six j hj hu).1 ha hb
  simpa only [Int.cast_one,one_mul,neg_mul,id,sq] using he

theorem Eneg : Front Eminus id (-1) 12000000000 := by
  apply front eminus_good
  intro j hj hu t _ ha hb
  have he := em_cell (a := A Eminus j - 12000000000) (b := B Eminus j)
    (z := ZEminus[j]?.getD 0) (six j hj hu).2.1 ha hb
  simpa only [Int.cast_neg,Int.cast_one,neg_neg,one_mul,neg_mul,id,sq] using he

theorem Ppos : Front Pplus (fun _ => 1) 1 1000000 := by
  apply front pplus_good
  intro j hj hu t _ ha hb
  have he := pe_cell (a := -A Pplus j - 1000000) (b := -B Pplus j) (s := 1)
    (by simpa only [pp,one_mul] using (six j hj hu).2.2.1) ha hb
  simpa only [neg_mul,one_mul] using he

theorem Pneg : Front Pminus (fun _ => 1) (-1) 1000000 := by
  apply front pminus_good
  intro j hj hu t _ ha hb
  have he := pe_cell (a := A Pminus j - 1000000) (b := B Pminus j) (s := -1)
    (by simpa only [pm,neg_mul,one_mul,sub_eq_add_neg] using (six j hj hu).2.2.2.1) ha hb
  simpa only [neg_neg,one_mul] using he

end Block
end
end Erdos708.FloorKernels
