module
public import Erdos708.FloorHarm
public import Erdos708.FloorAtom

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section

namespace Block
open Erdos708.Slim Erdos708.ProductClock

set_option maxHeartbeats 800000 in
theorem to_signed {g f : ℝ → ℝ} (h : LogLaws g) (ht : TailBound)
    {D : List Row} (hd : good D) {s e : ℤ} (hs : |(s:ℝ)| ≤ 1)
    (he : (0:ℝ) ≤ e) (hf : Front D f s e)
    {r R b : ℝ} (hr : ∀ t, 300 < t → (s:ℝ)*(f t-r*t) ≤ R)
    (hx : |r-sl D| ≤ 1/4000000)
    (hp : 0 ≤ R+1/4000000+tail D s)
    (hb : (s:ℝ)*off D g + 1/4000000 + (norm D + 1/4000000)*(14/250000) +
      1.4*((e:ℝ)/C+300*(1/4000000)+(R+1/4000000+tail D s)/300) ≤ b) :
    SignedCert g f (s:ℝ) r b := by
  obtain ⟨P,hv,hl,ho,hn⟩ := lift hd
  obtain ⟨Q,hq,hL,hO,hN⟩ := P.adjoin 1 (r-sl D) le_rfl false
  have hc := Cpos
  have hvq (t : ℝ) : Q.eval t = value D t+(r-sl D)*floorK 1 t := by
    rw [hq,hv,add_comm]; rfl
  have hy : |-(s:ℝ)*(r-sl D)| ≤ 1/4000000 := by
    rw [abs_mul,abs_neg]
    exact (mul_le_mul hs hx (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨Q,(e:ℝ)/C+300*(1/4000000),R+1/4000000+tail D s,by positivity,hp,?_,⟨?_,?_⟩,?_⟩
  · simp [hL,hl,slope]
  · intro t ha hb'
    simp only [hvq]
    have hfl : 0 ≤ floorK 1 t := Nat.cast_nonneg _
    have hfu : floorK 1 t ≤ 300 := by
      simp only [floorK,div_one]
      exact (Nat.floor_le (by linarith : 0 ≤ t)).trans hb'
    linarith only [hf t ha hb',mul_le_mul (abs_le.mp hy).2 hfu hfl (by norm_num : (0:ℝ) ≤ 1/4000000)]
  · intro t ha
    simp only [hvq]
    exact ht hd hs hr hx t ha
  rw [hO,hN,ho,hn]
  simp only [bias,Bool.false_eq_true,↓reduceIte,h.one,neg_zero,div_one]
  linarith only [hb,hx,(abs_le.mp hy).2]

theorem div_bounds (a b : ℤ) (hb : 0 < b) :
    (↑(a/b):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ (↑(a/b):ℝ)+1 := by
  have h : (0:ℝ)<b := by exact_mod_cast hb
  have hi := Int.mul_ediv_add_emod a b
  have hl := Int.emod_nonneg a hb.ne'
  have hu := Int.emod_lt_of_pos a hb
  constructor
  · apply (le_div_iff₀ h).mpr
    exact_mod_cast (show a/b*b ≤ a by rw [mul_comm];omega)
  apply (div_le_iff₀ h).mpr
  exact_mod_cast (show a ≤ (a/b+1)*b by rw [add_mul,one_mul,mul_comm];omega)

def slInt (r : Row) : ℤ := (if r.triangle then r.weight else 2*r.weight)/r.denom

def tlInt (s : ℤ) (r : Row) : ℤ :=
  if r.triangle then (s*r.weight*2400 + max 0 (-s*r.weight)*r.denom)/4800
  else max 0 (s*r.weight)

def ofInt (s : ℤ) (r : Row) : ℤ :=
  let z := -s*r.weight
  let m := if 0 ≤ z then hval r.denom 2 else lval r.denom 2
  z*(2*m+(if r.triangle then 3 else 2)*S)/((if r.triangle then 2 else 1)*r.denom*(S:ℤ))

theorem sl_bounds {r : Row} (h : 2 ≤ r.denom) :
    (slInt r:ℝ) ≤ C*(wt r*slope r.triangle (k r)) ∧
    C*(wt r*slope r.triangle (k r)) ≤ (slInt r:ℝ)+1 := by
  have hc := Cpos
  have hd : (0:ℝ)<r.denom := by exact_mod_cast (by omega : 0<r.denom)
  have hl := div_bounds (if r.triangle then r.weight else 2*r.weight) r.denom (by omega)
  have he : (C:ℝ)*(wt r*slope r.triangle (k r)) =
      (↑(if r.triangle then r.weight else 2*r.weight):ℝ)/r.denom := by
    unfold wt slope k
    split <;> push_cast <;> field_simp
  rw [he]
  exact hl

theorem tl_bounds (r : Row) (s : ℤ) :
    (tlInt s r:ℝ) ≤ C*atomTail s r ∧ C*atomTail s r ≤ (tlInt s r:ℝ)+1 := by
  have hc := Cpos
  have eq (a : ℤ) : (C:ℝ)*max 0 ((a:ℝ)*wt r) = (↑(max 0 (a*r.weight)):ℝ) := by
    rw [mul_max_of_nonneg _ _ hc.le,mul_zero]
    push_cast
    unfold wt
    congr 1
    field_simp
  unfold tlInt atomTail
  split
  · have he : (C:ℝ)*((s:ℝ)*wt r/2+max 0 (-(s:ℝ)*wt r)*k r/2400) =
        (↑(s*r.weight*2400 + max 0 (-s*r.weight)*r.denom):ℝ)/↑(4800:ℤ) := by
      have hq := eq (-s)
      rw [Int.cast_neg] at hq
      have hr : (C:ℝ)*wt r = r.weight := by unfold wt; field_simp
      simp only [Int.cast_add,Int.cast_mul,← hq]
      unfold k
      norm_num
      linarith only [congrArg (fun x : ℝ => (s:ℝ)*x) hr]
    rw [he]
    exact div_bounds _ _ (by decide)
  rw [eq]
  exact ⟨le_rfl,by linarith⟩

set_option maxHeartbeats 1000000 in
theorem of_bound {g : ℝ → ℝ} (h : LogSeries g) (s : ℤ) {r : Row} (hr : 2 ≤ r.denom) :
    (C:ℝ)*((s:ℝ)*(wt r*bias g r.triangle (k r))) ≤ (ofInt s r:ℝ)+1 := by
  let z := -s*r.weight
  let m := if 0 ≤ z then hval r.denom 2 else lval r.denom 2
  have hdn : 0 < r.denom := by omega
  have hl := ln_bounds h hdn (show 0<2 by decide)
  norm_num at hl
  have he : (z:ℝ)*(S*g (k r)) ≤ (z:ℝ)*m := by
    unfold m k
    split
    next hz => exact mul_le_mul_of_nonneg_left hl.2 (by exact_mod_cast hz)
    next hz => exact mul_le_mul_of_nonpos_left hl.1 (by exact_mod_cast le_of_not_ge hz)
  have hc := Cpos
  have hs := Spos
  have hd : (0:ℝ)<r.denom := by exact_mod_cast hdn
  have hb (u v : ℤ) (hu : 0<u) :
      (z:ℝ)*(2*g (k r)+v)/((u:ℝ)*r.denom) ≤
        (↑(z*(2*m+v*S)/(u*r.denom*(S:ℤ))):ℝ)+1 := by
    have hi := (div_bounds (z*(2*m+v*S)) (u*r.denom*(S:ℤ)) (by unfold S; positivity)).2
    apply le_trans _ hi
    push_cast
    have hp : (0:ℝ)<u := by exact_mod_cast hu
    field_simp
    linarith only [he]
  unfold ofInt
  change _ ≤ (↑(z*(2*m+(if r.triangle then 3 else 2)*S)/((if r.triangle then 2 else 1)*r.denom*(S:ℤ))):ℝ)+1
  unfold bias
  split
  · apply le_trans _ (hb 2 3 (by decide))
    unfold z wt k
    push_cast
    field_simp
    linarith
  apply le_trans _ (hb 1 2 (by decide))
  unfold z wt k
  push_cast
  field_simp
  linarith

def massInt (r : Row) : ℤ := |r.weight|
def total (code : Row → ℤ) (D : List Row) : ℤ := (D.map code).sum

theorem mass_eq (r : Row) : (C:ℝ)*|wt r| = (massInt r:ℝ) := by
  have hc := Cpos
  unfold wt massInt
  rw [abs_div,abs_of_pos hc,Int.cast_abs]
  field_simp

set_option maxHeartbeats 1000000 in
theorem total_bounds {g : ℝ → ℝ} (h : LogSeries g) (s : ℤ) {D : List Row} (hd : good D) :
    (total slInt D:ℝ) ≤ C*sl D ∧ C*sl D ≤ (total slInt D:ℝ)+D.length ∧
    (total (tlInt s) D:ℝ) ≤ C*tail D s ∧ C*tail D s ≤ (total (tlInt s) D:ℝ)+D.length ∧
    (C:ℝ)*((s:ℝ)*off D g) ≤ (total (ofInt s) D:ℝ)+D.length ∧
    (C:ℝ)*norm D = (total massInt D:ℝ) := by
  induction D with
  | nil => simp [total,sl,tail,off,norm]
  | cons r D ih =>
    have hr := hd r (by simp)
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih (fun x hx => hd x (by simp [hx]))
    obtain ⟨ha,hb⟩ := sl_bounds hr
    obtain ⟨hc,hd'⟩ := tl_bounds r s
    have he := of_bound h s hr
    have hf := mass_eq r
    simp only [sl,total,tail,off,norm,List.map_cons,List.sum_cons,List.length_cons,
      Int.cast_add,Nat.cast_add,Nat.cast_one] at *
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · linarith only [h₁,ha]
    · linarith only [h₂,hb]
    · linarith only [h₃,hc]
    · linarith only [h₄,hd']
    · linarith only [h₅,he]
    · linarith only [h₆,hf]

def scalarGate (D : List Row) (s l t o m : ℤ) :=
  decide (l-1000 ≤ total slInt D ∧ total slInt D+D.length ≤ l+1000 ∧
    t-10000000 ≤ total (tlInt s) D ∧ total (tlInt s) D+D.length ≤ t+10000000 ∧
    total (ofInt s) D+D.length ≤ o+10000000 ∧ total massInt D ≤ m)

theorem scalar_bounds {g : ℝ → ℝ} (h : LogSeries g) {D : List Row} (hd : good D)
    {s l t o m : ℤ} (hcheck : scalarGate D s l t o m = true) :
    (l:ℝ)-1000 ≤ C*sl D ∧ C*sl D ≤ (l:ℝ)+1000 ∧
    (t:ℝ)-10000000 ≤ C*tail D s ∧ C*tail D s ≤ (t:ℝ)+10000000 ∧
    (C:ℝ)*((s:ℝ)*off D g) ≤ (o:ℝ)+10000000 ∧ (C:ℝ)*norm D ≤ m := by
  obtain ⟨a,b,c,d,e,f⟩ := total_bounds h s hd
  unfold scalarGate at hcheck
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := of_decide_eq_true hcheck
  refine ⟨le_trans ?_ a,b.trans ?_,le_trans ?_ c,d.trans ?_,e.trans ?_,f.le.trans ?_⟩
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast h₃
  · exact_mod_cast h₄
  · exact_mod_cast h₅
  · exact_mod_cast h₆

end Block
end
end Erdos708.FloorKernels
