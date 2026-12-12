module
public import Erdos708.RampRawData
public import Mathlib.Tactic.Tauto

@[expose] public section


set_option warningAsError true
namespace Erdos708.ElementaryRamp

def endAt : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, p::ps => endAt p ps

theorem noPrime_sound {a b x : ℕ} (ok : noPrime a b = true)
    (ha : a ≤ x) (hb : x < b) (hB : b ≤ limit+1) : ¬x.Prime := by
  intro h
  have hm : x-a ∈ List.range (b-a) := List.mem_range.mpr (by omega)
  have hq := (List.all_eq_true.mp ok) (x-a) hm
  rw [show a+(x-a)=x by omega] at hq
  have hx : fastPrime x = true := (fastPrime_iff (by unfold limit at hB; omega)).mpr h
  simp [hx] at hq

theorem enum_bounds {xs : List ℕ} {a : ℕ} (ok : enumerationPage a xs = true)
    (ha : a ≤ limit) : a ≤ endAt a xs ∧ endAt a xs ≤ limit := by
  induction xs generalizing a with
  | nil => exact ⟨le_rfl,ha⟩
  | cons p ps ih =>
    simp only [enumerationPage,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h1 : a < p := by tauto
    have h2 : p ≤ limit := by tauto
    have hop : enumerationPage p ps = true := by tauto
    obtain ⟨hlo,hhi⟩ := ih hop h2
    exact ⟨h1.le.trans hlo,hhi⟩

/-- The checked gaps, not the generated prime labels, establish the
complete prime enumeration each batch claims. -/
theorem enum_exact {xs : List ℕ} {a x : ℕ} (ok : enumerationPage a xs = true)
    (ha : a ≤ limit) : x ∈ xs ↔ a < x ∧ x ≤ endAt a xs ∧ x.Prime := by
  induction xs generalizing a with
  | nil => simp [endAt]; omega
  | cons p ps ih =>
    simp only [enumerationPage,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h1 : a < p := by tauto
    have h2 : p ≤ limit := by tauto
    have h3 : noPrime (a+1) p = true := by tauto
    have h4 : enumerationPage p ps = true := by tauto
    have hp : p.Prime := (fastPrime_iff (by simpa [limit] using h2)).mp (by tauto)
    obtain ⟨hlo,_⟩ := enum_bounds h4 h2
    simp only [endAt,List.mem_cons,ih h4 h2]
    constructor
    · rintro (rfl | ⟨hxp,hxy,hx⟩)
      · exact ⟨h1,hlo,hp⟩
      · exact ⟨h1.trans hxp,hxy,hx⟩
    · rintro ⟨hxa,hxy,hx⟩
      rcases lt_trichotomy x p with hl|he|hg
      · exact False.elim (noPrime_sound h3 (by omega) hl (by omega) hx)
      · exact Or.inl he
      · exact Or.inr ⟨hg,hxy,hx⟩

theorem endAt_append (a : ℕ) (xs ys : List ℕ) :
    endAt a (xs++ys) = endAt (endAt a xs) ys := by
  induction xs generalizing a <;> simp [endAt, *]

theorem enumeration_append (a : ℕ) (xs ys : List ℕ) :
    enumerationPage a (xs++ys) =
      (enumerationPage a xs && enumerationPage (endAt a xs) ys) := by
  induction xs generalizing a <;> simp [enumerationPage,endAt,Bool.and_assoc, *]

theorem numerical_append (s : RawState) (xs ys : List ℕ) :
    numericalPage s (xs++ys) =
      ((numericalPage (numericalPage s xs).1 ys).1,
        (numericalPage s xs).2 && (numericalPage (numericalPage s xs).1 ys).2) := by
  induction xs generalizing s <;> simp [numericalPage,Bool.and_assoc, *]

theorem noPrime_final {x : ℕ} (ha : 249989 < x) (hx : x ≤ limit) :
    ¬x.Prime :=
  noPrime_sound final_gap (by omega) (by unfold limit at hx; omega) (by decide)


end Erdos708.ElementaryRamp
