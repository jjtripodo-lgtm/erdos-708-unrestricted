module
public import Erdos708.RampEnumeration

@[expose] public section


set_option warningAsError true
namespace Erdos708.ElementaryRamp

theorem endAt_getLastD (a : ℕ) (ps : List ℕ) :
    endAt a ps = ps.getLastD a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simpa only [endAt,List.getLastD_cons] using ih p

/-- Adjacent batches must use the same exact endpoint and state. -/
def Links (last : ℕ) (finish : RawState) : ℕ → RawState → List Batch → Prop
  | a,s,[] => a = last ∧ s = finish
  | a,s,b::bs => b.prev = a ∧ b.start = s ∧ Links last finish b.last b.finish bs

instance (last : ℕ) (finish : RawState) (a : ℕ) (s : RawState) (bs : List Batch) :
    Decidable (Links last finish a s bs) := by
  induction bs generalizing a s <;> unfold Links <;> infer_instance

theorem join {last : ℕ} {finish s : RawState} {a : ℕ} {bs : List Batch}
    (hc : List.Forall Batch.checked bs) (hl : Links last finish a s bs) :
    let ps := bs.flatMap Batch.primes
    numericalPage s ps = (finish,true) ∧ enumerationPage a ps = true ∧
      endAt a ps = last := by
  induction bs generalizing a s with
  | nil =>
    obtain ⟨rfl,rfl⟩ := hl
    exact ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨hp,hs,hl'⟩ := hl
    obtain ⟨hB,hbs⟩ := (List.forall_cons _ _ _).mp hc
    obtain ⟨hN,hE,hLast⟩ := hB
    have hEnd : endAt b.prev b.primes = b.last := by
      rw [endAt_getLastD,List.getLastD_eq_getLast?,hLast]
      rfl
    obtain ⟨hN',hE',hL'⟩ := ih hbs hl'
    simp only [List.flatMap_cons]
    rw [← hp,← hs,numerical_append,enumeration_append,endAt_append,hN,hE,hEnd]
    simp [hN',hE',hL']

end Erdos708.ElementaryRamp
