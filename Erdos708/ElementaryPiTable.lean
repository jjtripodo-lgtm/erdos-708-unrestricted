module
public import Erdos708.ElementaryPiFast
public import Erdos708.SlimBase

@[expose] public section


set_option warningAsError true
set_option maxRecDepth 50000
set_option maxHeartbeats 0

namespace Erdos708.ElementaryPi
open Nat

def S : ℕ := Erdos708.Slim.S

def lowLog (n : ℕ) : ℕ :=
  let k := n.log2
  Erdos708.Slim.lowLog n (2^k) + k*Erdos708.Slim.lowLog 2 1

def highLog (n : ℕ) : ℕ := lowLog n + 10000*(n.log2+1)

def cuts : Array ℕ := #[5, 7, 11, 13, 17, 19, 23, 27, 30, 35, 40, 43, 47, 53, 59, 67,
  73, 79, 83, 89, 97, 103, 109, 113, 127, 139, 151, 163, 179, 193, 211, 229,
  251, 271, 283, 300, 313, 331, 349, 367, 383, 401, 421, 439, 461, 479, 499, 521,
  557, 593, 619, 647, 673, 709, 743, 787, 827, 877, 929, 983, 1039, 1093, 1153, 1223,
  1291, 1373, 1459, 1553, 1627, 1723, 1847, 1987, 2129, 2281, 2423, 2617, 2791, 2999, 3251, 3517,
  3779, 4057, 4363, 4721, 5099, 5519, 5981, 6473, 6997, 7591, 8269, 9007, 9787, 10657, 11681, 12757,
  13931, 15269, 16729, 18311, 20123, 22109, 24239, 26711, 29429, 30001]
def counts : Array ℕ := #[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18,
  20, 21, 22, 23, 24, 26, 28, 29, 30, 33, 35, 37, 40, 43, 46, 49,
  53, 57, 60, 62, 64, 66, 69, 72, 75, 78, 81, 84, 88, 91, 94, 97,
  101, 107, 113, 117, 121, 126, 131, 137, 143, 150, 157, 165, 174, 182, 190, 199,
  209, 219, 231, 244, 257, 268, 282, 299, 319, 338, 359, 379, 405, 429, 457, 490,
  525, 559, 595, 635, 680, 728, 781, 839, 899, 964, 1036, 1118, 1206, 1299, 1401, 1521,
  1646, 1781, 1933, 2098, 2275, 2477, 2696, 2929, 3197, 3245]

def cut (i : ℕ) : ℕ := cuts[i]?.getD 0
def cnt (i : ℕ) : ℕ := counts[i]?.getD 0
def countBefore (n : ℕ) := Nat.primeCounting' n

def Good (i : ℕ) : Prop :=
  cut i < cut (i+1) ∧
  cnt (i+1) = cnt i + Nat.count (fun n => fastPrime (cut i + n) = true) (cut (i+1)-cut i) ∧
  (cut i < 300 → cut (i+1) ≤ 300) ∧
  cnt (i+1) * highLog (cut i) * 100 ≤
    S * (cut i) * (if cut i < 300 then 126 else 122) ∧
  (27 ≤ cut i → (cnt i + if fastPrime (cut i) = true then 1 else 0) * lowLog (cut (i+1))
      ≥ S * cut (i+1)) ∧
  (cut i < 27 → cut (i+1) ≤ 27)

instance (i : ℕ) : Decidable (Good i) := by unfold Good; infer_instance

private theorem page0 : ∀ j : Fin 3, Good (0 + j.val) := by decide +kernel

private theorem page3 : ∀ j : Fin 3, Good (3 + j.val) := by decide +kernel

private theorem page6 : ∀ j : Fin 3, Good (6 + j.val) := by decide +kernel

private theorem page9 : ∀ j : Fin 3, Good (9 + j.val) := by decide +kernel

private theorem page12 : ∀ j : Fin 3, Good (12 + j.val) := by decide +kernel

private theorem page15 : ∀ j : Fin 3, Good (15 + j.val) := by decide +kernel

private theorem page18 : ∀ j : Fin 3, Good (18 + j.val) := by decide +kernel

private theorem page21 : ∀ j : Fin 3, Good (21 + j.val) := by decide +kernel

private theorem page24 : ∀ j : Fin 3, Good (24 + j.val) := by decide +kernel

private theorem page27 : ∀ j : Fin 3, Good (27 + j.val) := by decide +kernel

private theorem page30 : ∀ j : Fin 3, Good (30 + j.val) := by decide +kernel

private theorem page33 : ∀ j : Fin 3, Good (33 + j.val) := by decide +kernel

private theorem page36 : ∀ j : Fin 3, Good (36 + j.val) := by decide +kernel

private theorem page39 : ∀ j : Fin 3, Good (39 + j.val) := by decide +kernel

private theorem page42 : ∀ j : Fin 3, Good (42 + j.val) := by decide +kernel

private theorem page45 : ∀ j : Fin 3, Good (45 + j.val) := by decide +kernel

private theorem page48 : ∀ j : Fin 3, Good (48 + j.val) := by decide +kernel

private theorem page51 : ∀ j : Fin 3, Good (51 + j.val) := by decide +kernel

private theorem page54 : ∀ j : Fin 3, Good (54 + j.val) := by decide +kernel

private theorem page57 : ∀ j : Fin 3, Good (57 + j.val) := by decide +kernel

private theorem page60 : ∀ j : Fin 3, Good (60 + j.val) := by decide +kernel

private theorem page63 : ∀ j : Fin 3, Good (63 + j.val) := by decide +kernel

private theorem page66 : ∀ j : Fin 3, Good (66 + j.val) := by decide +kernel

private theorem page69 : ∀ j : Fin 3, Good (69 + j.val) := by decide +kernel

private theorem page72 : ∀ j : Fin 3, Good (72 + j.val) := by decide +kernel

private theorem page75 : ∀ j : Fin 3, Good (75 + j.val) := by decide +kernel

private theorem page78 : ∀ j : Fin 3, Good (78 + j.val) := by decide +kernel

private theorem page81 : ∀ j : Fin 3, Good (81 + j.val) := by decide +kernel

private theorem page84 : ∀ j : Fin 3, Good (84 + j.val) := by decide +kernel

private theorem page87 : ∀ j : Fin 3, Good (87 + j.val) := by decide +kernel

private theorem page90 : ∀ j : Fin 3, Good (90 + j.val) := by decide +kernel

private theorem page93 : ∀ j : Fin 3, Good (93 + j.val) := by decide +kernel

private theorem page96 : ∀ j : Fin 3, Good (96 + j.val) := by decide +kernel

private theorem page99 : ∀ j : Fin 3, Good (99 + j.val) := by decide +kernel

private theorem page102 : ∀ j : Fin 3, Good (102 + j.val) := by decide +kernel

theorem good {i : ℕ} (hi : i < 105) : Good i := by
  by_cases h0 : i < 3
  · have he : 0 + (i-0) = i := by omega
    simpa only [he] using page0 ⟨i-0,by omega⟩
  by_cases h3 : i < 6
  · have he : 3 + (i-3) = i := by omega
    simpa only [he] using page3 ⟨i-3,by omega⟩
  by_cases h6 : i < 9
  · have he : 6 + (i-6) = i := by omega
    simpa only [he] using page6 ⟨i-6,by omega⟩
  by_cases h9 : i < 12
  · have he : 9 + (i-9) = i := by omega
    simpa only [he] using page9 ⟨i-9,by omega⟩
  by_cases h12 : i < 15
  · have he : 12 + (i-12) = i := by omega
    simpa only [he] using page12 ⟨i-12,by omega⟩
  by_cases h15 : i < 18
  · have he : 15 + (i-15) = i := by omega
    simpa only [he] using page15 ⟨i-15,by omega⟩
  by_cases h18 : i < 21
  · have he : 18 + (i-18) = i := by omega
    simpa only [he] using page18 ⟨i-18,by omega⟩
  by_cases h21 : i < 24
  · have he : 21 + (i-21) = i := by omega
    simpa only [he] using page21 ⟨i-21,by omega⟩
  by_cases h24 : i < 27
  · have he : 24 + (i-24) = i := by omega
    simpa only [he] using page24 ⟨i-24,by omega⟩
  by_cases h27 : i < 30
  · have he : 27 + (i-27) = i := by omega
    simpa only [he] using page27 ⟨i-27,by omega⟩
  by_cases h30 : i < 33
  · have he : 30 + (i-30) = i := by omega
    simpa only [he] using page30 ⟨i-30,by omega⟩
  by_cases h33 : i < 36
  · have he : 33 + (i-33) = i := by omega
    simpa only [he] using page33 ⟨i-33,by omega⟩
  by_cases h36 : i < 39
  · have he : 36 + (i-36) = i := by omega
    simpa only [he] using page36 ⟨i-36,by omega⟩
  by_cases h39 : i < 42
  · have he : 39 + (i-39) = i := by omega
    simpa only [he] using page39 ⟨i-39,by omega⟩
  by_cases h42 : i < 45
  · have he : 42 + (i-42) = i := by omega
    simpa only [he] using page42 ⟨i-42,by omega⟩
  by_cases h45 : i < 48
  · have he : 45 + (i-45) = i := by omega
    simpa only [he] using page45 ⟨i-45,by omega⟩
  by_cases h48 : i < 51
  · have he : 48 + (i-48) = i := by omega
    simpa only [he] using page48 ⟨i-48,by omega⟩
  by_cases h51 : i < 54
  · have he : 51 + (i-51) = i := by omega
    simpa only [he] using page51 ⟨i-51,by omega⟩
  by_cases h54 : i < 57
  · have he : 54 + (i-54) = i := by omega
    simpa only [he] using page54 ⟨i-54,by omega⟩
  by_cases h57 : i < 60
  · have he : 57 + (i-57) = i := by omega
    simpa only [he] using page57 ⟨i-57,by omega⟩
  by_cases h60 : i < 63
  · have he : 60 + (i-60) = i := by omega
    simpa only [he] using page60 ⟨i-60,by omega⟩
  by_cases h63 : i < 66
  · have he : 63 + (i-63) = i := by omega
    simpa only [he] using page63 ⟨i-63,by omega⟩
  by_cases h66 : i < 69
  · have he : 66 + (i-66) = i := by omega
    simpa only [he] using page66 ⟨i-66,by omega⟩
  by_cases h69 : i < 72
  · have he : 69 + (i-69) = i := by omega
    simpa only [he] using page69 ⟨i-69,by omega⟩
  by_cases h72 : i < 75
  · have he : 72 + (i-72) = i := by omega
    simpa only [he] using page72 ⟨i-72,by omega⟩
  by_cases h75 : i < 78
  · have he : 75 + (i-75) = i := by omega
    simpa only [he] using page75 ⟨i-75,by omega⟩
  by_cases h78 : i < 81
  · have he : 78 + (i-78) = i := by omega
    simpa only [he] using page78 ⟨i-78,by omega⟩
  by_cases h81 : i < 84
  · have he : 81 + (i-81) = i := by omega
    simpa only [he] using page81 ⟨i-81,by omega⟩
  by_cases h84 : i < 87
  · have he : 84 + (i-84) = i := by omega
    simpa only [he] using page84 ⟨i-84,by omega⟩
  by_cases h87 : i < 90
  · have he : 87 + (i-87) = i := by omega
    simpa only [he] using page87 ⟨i-87,by omega⟩
  by_cases h90 : i < 93
  · have he : 90 + (i-90) = i := by omega
    simpa only [he] using page90 ⟨i-90,by omega⟩
  by_cases h93 : i < 96
  · have he : 93 + (i-93) = i := by omega
    simpa only [he] using page93 ⟨i-93,by omega⟩
  by_cases h96 : i < 99
  · have he : 96 + (i-96) = i := by omega
    simpa only [he] using page96 ⟨i-96,by omega⟩
  by_cases h99 : i < 102
  · have he : 99 + (i-99) = i := by omega
    simpa only [he] using page99 ⟨i-99,by omega⟩
  have he : 102 + (i-102) = i := by omega
  simpa only [he] using page102 ⟨i-102,by omega⟩

theorem cut_zero : cut 0 = 5 := by decide +kernel
theorem cut_last : cut 105 = 30001 := by decide +kernel
theorem cut_le_last {i : ℕ} (hi : i ≤ 105) : cut i ≤ 30001 :=
  (show ∀ j : Fin 106, cut j.val ≤ 30001 from by decide +kernel) ⟨i,by omega⟩

theorem last_cnt : cnt 105 = 3245 := by decide +kernel
theorem last_ratio : 1000 * cnt 105 * highLog 30000 ≤ 1120 * 30000 * S := by decide +kernel

theorem exact_count {i : ℕ} (hi : i ≤ 105) : cnt i = countBefore (cut i) := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have h := good (show i < 105 by omega)
    have hstep := h.2.1
    have hinc := h.1
    have hcut : cut (i+1) = cut i + (cut (i+1) - cut i) := by omega
    rw [hstep, ih (by omega), count_fast (cut_le_last (by omega))]
    unfold countBefore Nat.primeCounting'
    rw [← Nat.count_add]
    exact congrArg (Nat.count Nat.Prime) hcut.symm

theorem cover_aux {n i : ℕ} (hi : i ≤ 105) (hn : 5 ≤ n) (hni : n < cut i) :
    ∃ j < i, cut j ≤ n ∧ n < cut (j+1) := by
  induction i with
  | zero => rw [cut_zero] at hni; omega
  | succ i ih =>
    by_cases h : n < cut i
    · obtain ⟨j,hj,a,b⟩ := ih (by omega) h
      exact ⟨j,by omega,a,b⟩
    · exact ⟨i,by omega,by omega,hni⟩

theorem cover {n : ℕ} (hn : 5 ≤ n) (hn' : n ≤ 30000) :
    ∃ i < 105, cut i ≤ n ∧ n < cut (i+1) :=
  cover_aux le_rfl hn (by rw [cut_last]; omega)

theorem pi_30000 : Nat.primeCounting 30000 = 3245 := by
  simpa [countBefore,Nat.primeCounting,cut_last,last_cnt] using (exact_count (i := 105) le_rfl).symm


end Erdos708.ElementaryPi
