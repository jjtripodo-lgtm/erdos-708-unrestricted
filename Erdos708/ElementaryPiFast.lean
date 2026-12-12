module
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

set_option warningAsError true
namespace Erdos708.ElementaryPi

def factorial173 : ℕ := 36927733697396923753829554635211962404299715564140382424433649868278555214296659802052327860953228596413291334931704037143411082635200789592708437910693220744422451783693904122568819692138717826140678603271725989637483256524946200711557865266227200777205900363920166407372800000000000000000000000000000000000000000
theorem factorial173_eq : factorial173 = (173:ℕ).factorial := by decide +kernel

def divisorKey (n : ℕ) := if n ≤ 174 then (n-1).factorial else factorial173
def fastPrime (n : ℕ) : Bool := decide (2 ≤ n ∧ Nat.gcd n (divisorKey n) = 1)

private theorem divisorKey_eq (n : ℕ) : divisorKey n = (min 173 (n-1)).factorial := by
  unfold divisorKey
  split_ifs with hn
  · rw [min_eq_right (by omega)]
  · rw [min_eq_left (by omega),factorial173_eq]

private theorem not_dvd_fact_of_lt {p : ℕ} (hp : p.Prime) (m : ℕ) (h : m<p) :
    ¬ p ∣ m.factorial := by
  induction m with
  | zero => exact hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro hm
    rcases hp.dvd_mul.mp hm with hd | hd
    · exact (Nat.not_le.mpr h) (Nat.le_of_dvd (Nat.succ_pos _) hd)
    · exact ih (by omega) hd

theorem fastPrime_iff {n : ℕ} (hn : n ≤ 30001) : fastPrime n = true ↔ n.Prime := by
  rw [fastPrime, decide_eq_true_eq, divisorKey_eq]
  constructor
  · rintro ⟨h2,hg⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨h2,?_⟩
    intro d hd hsq hdv
    have h0 : 0 < d := by omega
    have h1 : d ≤ n-1 := by
      have hh := Nat.sqrt_lt_self h2
      omega
    have hs : Nat.sqrt 30001 < 174 := Nat.sqrt_lt.mpr (by decide +kernel)
    have hh : d ≤ 173 := by
      have := hsq.trans (Nat.sqrt_le_sqrt hn)
      omega
    have hdf : d ∣ (min 173 (n-1)).factorial := Nat.dvd_factorial h0 (le_min hh h1)
    have hz := Nat.dvd_gcd hdv hdf
    rw [hg] at hz
    have hle := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) hz
    omega
  · intro h
    have hmin : min 173 (n-1) < n := by
      have := min_le_right 173 (n-1)
      have := h.two_le
      omega
    exact ⟨h.two_le,h.coprime_iff_not_dvd.mpr (not_dvd_fact_of_lt h _ hmin)⟩

theorem count_fast {a b : ℕ} (hb : b ≤ 30001) :
    Nat.count (fun n ↦ fastPrime (a+n) = true) (b-a) =
      Nat.count (fun n ↦ (a+n).Prime) (b-a) := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext n
  simp only [Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨hn,(fastPrime_iff (by omega)).mp h⟩
  · rintro ⟨hn,h⟩
    exact ⟨hn,(fastPrime_iff (by omega)).mpr h⟩

set_option maxHeartbeats 4000000 in
theorem pi_fast_probe : Nat.count (fun j => fastPrime (29101+j)=true) 32 = 4 :=
  by decide +kernel

end Erdos708.ElementaryPi
