module
public import Erdos708.DoubleCanonical

@[expose] public section


set_option warningAsError true

namespace Erdos708.Double
open Finset

/-- All primes strictly below the input. -/
def primeCut (s : ℕ) : Finset ℕ := (range s).filter Nat.Prime

theorem mem_primeCut {p s : ℕ} : p ∈ primeCut s ↔ p < s ∧ p.Prime := by
  simp [primeCut]

/-- Strictly alternating prime colors, starting with false at 2. -/
def primeColor (p : ℕ) : Bool := decide ((primeCut p).card % 2 = 1)

noncomputable def priorPrime (p : ℕ) : ℕ := finTop (primeCut p)

theorem prior_mem {p : ℕ} (hp : 2 < p) : priorPrime p ∈ primeCut p :=
  finTop_mem ⟨2,mem_primeCut.mpr ⟨hp,Nat.prime_two⟩⟩

theorem le_prior_of_prime_lt {p q : ℕ} (hq : q.Prime) (hqp : q < p) :
    q ≤ priorPrime p :=
  le_finTop (mem_primeCut.mpr ⟨hqp,hq⟩)

theorem primeCut_prior_insert {p : ℕ} (hp : 2 < p) :
    primeCut p = insert (priorPrime p) (primeCut (priorPrime p)) := by
  have h := mem_primeCut.mp (prior_mem hp)
  ext q
  simp only [mem_insert,mem_primeCut]
  constructor
  · intro hq
    have hle := le_prior_of_prime_lt hq.2 hq.1
    rcases lt_or_eq_of_le hle with hl | he
    · exact Or.inr ⟨hl,hq.2⟩
    · exact Or.inl he
  · rintro (rfl | ⟨hq,hprime⟩)
    · exact h
    · exact ⟨hq.trans h.1,hprime⟩

theorem prior_opp_color {p : ℕ} (hp : 2 < p) :
    primeColor (priorPrime p) ≠ primeColor p := by
  have hn : priorPrime p ∉ primeCut (priorPrime p) :=
    fun hm ↦ Nat.lt_irrefl _ (mem_primeCut.mp hm).1
  have hc := congrArg card (primeCut_prior_insert hp)
  rw [card_insert_of_notMem hn] at hc
  unfold primeColor
  rw [hc]
  intro he
  by_cases hm : (primeCut (priorPrime p)).card % 2 = 1
  · rw [decide_eq_true hm] at he
    have h := of_decide_eq_true he.symm
    omega
  · rw [decide_eq_false hm] at he
    have h : ¬ (((primeCut (priorPrime p)).card + 1) % 2 = 1) := by
      exact of_decide_eq_false he.symm
    omega

theorem same_color_below_prior {p q : ℕ}
    (hp : 2 < p) (hq : q.Prime) (hlt : q < p) (hc : primeColor q = primeColor p) :
    q < priorPrime p :=
  lt_of_le_of_ne (le_prior_of_prime_lt hq hlt)
    (fun he ↦ prior_opp_color hp (he ▸ hc))

theorem prior_injective_on_primes :
    Set.InjOn priorPrime {p | p.Prime ∧ 2 < p} := by
  intro p hp q hq he
  rcases lt_trichotomy p q with h | h | h
  · have hl := le_prior_of_prime_lt hp.1 h
    have hh := (mem_primeCut.mp (prior_mem hp.2)).1
    omega
  · exact h
  · have hl := le_prior_of_prime_lt hq.1 h
    have hh := (mem_primeCut.mp (prior_mem hq.2)).1
    omega


end Erdos708.Double
