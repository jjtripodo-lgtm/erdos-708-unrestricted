module
public import Erdos708.FloorTangent

@[expose] public section

set_option warningAsError true
namespace Erdos708.FloorKernels
open Finset
noncomputable section


theorem Mix.adjoin (P : Mix ℕ) (k c : ℝ) (hk : 1 ≤ k) (b : Bool) :
    ∃ Q : Mix ℕ,
      (∀ t, Q.eval t = c*atom b k t + P.eval t) ∧
      Q.linear = c*slope b k + P.linear ∧
      (∀ g, Q.offset g = c*bias g b k+P.offset g) ∧ Q.mass = |c|+P.mass := by
  let i := P.cells.sup id + 1
  have hne : i ∉ P.cells := fun hi =>
    (Nat.not_succ_le_self _) (show i ≤ P.cells.sup id from le_sup (f := id) hi)
  let Q : Mix ℕ := {
    cells := insert i P.cells
    isTri := fun j => if j=i then b else P.isTri j
    width := fun j => if j=i then k else P.width j
    coeff := fun j => if j=i then c else P.coeff j
    admissible := by
      intro j hj
      split
      · exact hk
      exact P.admissible j ((mem_insert.mp hj).resolve_left (by assumption))
  }
  have hh : ∀ j ∈ P.cells, j ≠ i := fun j hj he => hne (he ▸ hj)
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro t
    simp only [Q,Mix.eval,sum_insert hne, ↓reduceIte]
    congr 1
    exact sum_congr rfl fun j hj => by simp [hh j hj]
  · simp only [Q,Mix.linear,sum_insert hne, ↓reduceIte]
    congr 1
    exact sum_congr rfl fun j hj => by simp [hh j hj]
  · intro g
    simp only [Q,Mix.offset,sum_insert hne, ↓reduceIte]
    congr 1
    exact sum_congr rfl fun j hj => by simp [hh j hj]
  simp only [Q,Mix.mass,sum_insert hne, ↓reduceIte]
  congr 1
  exact sum_congr rfl fun j hj => by simp [hh j hj]

namespace Block
def C : ℕ := 10^12
structure Row where
  denom : ℕ
  weight : ℤ
  triangle : Bool
  deriving Repr

def k (r : Row) : ℝ := (r.denom:ℝ)/2
def wt (r : Row) : ℝ := (r.weight:ℝ)/C
def good (D : List Row) : Prop := ∀ r ∈ D, 2 ≤ r.denom

def value (D : List Row) (t : ℝ) :=
  (D.map (fun r => wt r * atom r.triangle (k r) t)).sum

def sl (D : List Row) :=
  (D.map (fun r => wt r * slope r.triangle (k r))).sum

def off (D : List Row) (g : ℝ → ℝ) :=
  (D.map (fun r => wt r * bias g r.triangle (k r))).sum

def norm (D : List Row) :=
  (D.map (fun r => |wt r|)).sum

theorem lift {D : List Row} (hd : good D) :
    ∃ P : Mix ℕ, (∀ t, P.eval t = value D t) ∧ P.linear = sl D ∧
      (∀ g, P.offset g = off D g) ∧ P.mass = norm D := by
  induction D with
  | nil =>
    refine ⟨⟨∅,fun _ => false,fun _ => 1,fun _ => 0,by simp⟩,?_⟩
    simp [Mix.eval,Mix.linear,Mix.offset,Mix.mass,value,sl,off,norm]
  | cons r D ih =>
    obtain ⟨P,hv,hl,ho,hn⟩ := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have hk : 1 ≤ k r := by
      have h' : (2:ℝ) ≤ r.denom := by exact_mod_cast hd r (by simp)
      unfold k
      linarith
    obtain ⟨Q,hq,hs,hg,hm⟩ := P.adjoin (k r) (wt r) hk r.triangle
    refine ⟨Q,?_,?_,?_,?_⟩
    · intro t; rw [hq, hv]; simp [value]
    · rw [hs,hl]; simp [sl]
    · intro g; rw [hg,ho]; simp [off]
    rw [hm,hn]; simp [norm]

def lin (j : ℕ) (r : Row) : ℤ := r.weight * (j/r.denom:ℕ)
def con (j : ℕ) (r : Row) : ℤ :=
  if r.triangle then -lin j r * ((j/r.denom:ℕ)+1:ℤ) * r.denom else 0

def A (D : List Row) (j : ℕ) := (D.map (lin j)).sum
def B (D : List Row) (j : ℕ) := (D.map (con j)).sum

theorem index {t : ℝ} {j d : ℕ} (hd : 0 < d) (ha : (j:ℝ) ≤ 2*t)
    (hb : 2*t < (j:ℝ)+1) : ⌊t / (d/2:ℝ)⌋₊ = j/d := by
  have hp : 0 < (d:ℝ)/2 := by
    have : (0:ℝ)<d := by exact_mod_cast hd
    linarith
  have ht : 0 ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  apply Nat.floor_eq_iff (div_nonneg ht hp.le) |>.mpr
  constructor
  · apply (le_div_iff₀ hp).mpr
    have h := Nat.div_mul_le_self j d
    have h' : ((j/d:ℕ):ℝ)*d ≤ j := by exact_mod_cast h
    linarith
  apply (div_lt_iff₀ hp).mpr
  have h := Nat.lt_mul_div_succ j hd
  have h' : (j:ℝ)+1 ≤ d*(((j/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.succ_le_of_lt h
  linarith

theorem frame {D : List Row} (hd : good D) {j : ℕ} {t : ℝ} (ht : 0 < t)
    (ha : (j:ℝ) ≤ 2*t) (hb : 2*t < (j:ℝ)+1) :
    4*C*t*value D t = 4*A D j*t + B D j := by
  induction D with
  | nil => simp [A,B,value]
  | cons r D ih =>
    have hh := hd r (by simp)
    have hk : 0 < r.denom := by omega
    have hidx : floorK (k r) t = ((j/r.denom:ℕ):ℝ) := by
      unfold floorK k
      rw [index hk ha hb]
    have hrow : 4*C*t*(wt r * atom r.triangle (k r) t) = 4*lin j r*t + con j r := by
      have hk' : (0:ℝ) < r.denom := by exact_mod_cast hk
      have hC : (0:ℝ) < C := by norm_num [C]
      cases he : r.triangle <;> simp only [atom,triK,wt,con,he,hidx,lin,Bool.false_eq_true,↓reduceIte]
      all_goals simp only [k, Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one]; field_simp; ring
    have hi := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    simp only [value,A,B,List.map_cons,List.sum_cons,Int.cast_add] at hi ⊢
    linarith only [hi,hrow]

end Block
end
end Erdos708.FloorKernels
