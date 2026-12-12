module
public import Erdos708.ClassifiedRows

@[expose] public section

set_option warningAsError true
namespace Erdos708.IntegerTangent
open Finset

/-- Integrality matters: (d-k)(d-k-1) is never negative for integer d. -/
theorem tangent (k d : ℕ) : 2*k*d + d ≤ d*d + k*(k+1) := by
  rw [Nat.mul_assoc, two_mul]
  by_cases h : d ≤ k
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm u d]
    omega
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ d by omega)
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_comm u k]
    omega

variable {D X : Type} [DecidableEq D] [DecidableEq X]

def bit (b : D → Finset X) (i : D) (x : X) : ℕ := if x ∈ b i then 1 else 0
def degree (S : Finset D) (b : D → Finset X) (x : X) : ℕ := ∑ i ∈ S, bit b i x
def pairs (S : Finset D) (b : D → Finset X) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (b i ∩ b j).card

omit [DecidableEq D] in
private theorem first (S : Finset D) (b : D → Finset X) :
    ∑ x ∈ S.biUnion b, degree S b x = ∑ i ∈ S, (b i).card := by
  unfold degree
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have he : (S.biUnion b).filter (fun x ↦ x ∈ b i) = b i := by
    ext x
    exact ⟨fun hx ↦ (mem_filter.mp hx).2,
      fun hx ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,hx⟩,hx⟩⟩
  simp only [bit, sum_boole, he, Nat.cast_id]

omit [DecidableEq D] in
private theorem cross (S : Finset D) (b : D → Finset X) (i j : D) (hi : i ∈ S) :
    ∑ x ∈ S.biUnion b, bit b i x * bit b j x = (b i ∩ b j).card := by
  have he : (S.biUnion b).filter (fun x ↦ x ∈ b i ∩ b j) = b i ∩ b j := by
    ext x
    exact ⟨fun hx ↦ (mem_filter.mp hx).2,
      fun hx ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,(mem_inter.mp hx).1⟩,hx⟩⟩
  have hb : ∀ x, bit b i x * bit b j x = if x ∈ b i ∩ b j then 1 else 0 := by
    intro x
    by_cases h : x ∈ b i <;> simp [bit,h]
  simp only [hb,sum_boole,he,Nat.cast_id]

private theorem second (S : Finset D) (b : D → Finset X) :
    ∑ x ∈ S.biUnion b, degree S b x * degree S b x =
      pairs S b + ∑ i ∈ S, (b i).card := by
  simp only [degree,sum_mul,mul_sum]
  rw [sum_comm, pairs, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  have ho := sum_erase_add S (fun j ↦ (b i ∩ b j).card) hi
  rw [inter_self] at ho
  rw [ho]
  exact sum_congr rfl (fun j _ ↦ by simpa only [Nat.mul_comm] using cross S b i j hi)

/-- Exact integer lower bound on distinct sites. The pair count is
ordered, so each off-diagonal intersection is counted twice. -/
theorem bound (S : Finset D) (b : D → Finset X) (k : ℕ) :
    2*k*(∑ i ∈ S, (b i).card) ≤ pairs S b + (S.biUnion b).card*(k*(k+1)) := by
  have h := sum_le_sum (s := S.biUnion b) (fun x _ ↦ tangent k (degree S b x))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum, first, second,
    sum_const_nat (m := k*(k+1)) (fun _ _ ↦ rfl)] at h
  omega

/-- Integer-only check: a witness k paying the requested D sites requires
one strict comparison, not division, floating point, or square roots. -/
theorem screen (S : Finset D) (b : D → Finset X) (k T B need : ℕ)
    (hT : T ≤ ∑ i ∈ S, (b i).card) (hB : pairs S b ≤ B)
    (h : B + (need-1)*(k*(k+1)) < 2*k*T) :
    need ≤ (S.biUnion b).card := by
  by_contra! hn
  have hu := Nat.mul_le_mul_right (k*(k+1)) (show (S.biUnion b).card ≤ need-1 by omega)
  exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hT).trans
    ((bound S b k).trans (Nat.add_le_add hB hu)))) h

end Erdos708.IntegerTangent
