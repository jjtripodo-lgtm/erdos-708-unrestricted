module
public import Erdos708.SlimChecks
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section


set_option warningAsError true
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Erdos708.Slim

private theorem span_intro {a b : ℕ} {p : ℕ → Bool} (h : Segment p a b) :
    span a b p = true := by
  unfold span
  suffices hh : ∀ n ≤ b-a, ball (fun i => p (a+i)) n = true from hh _ le_rfl
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    rw [ball, Bool.and_eq_true]
    exact ⟨h (a+n) (by omega) (by omega), ih (by omega)⟩

theorem prime600_iff {x : ℕ} : prime600 x = true ↔ x.Prime ∧ x ≤ 600 := by
  rw [prime600, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h2,h6⟩,hs⟩
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩, h6⟩
    intro m hm hsq hd
    have hm' : m < 25 := lt_of_le_of_lt hsq
      (lt_of_le_of_lt (Nat.sqrt_le_sqrt h6) (Nat.sqrt_lt.mpr (by decide)))
    have hlt := lt_of_le_of_lt hsq (Nat.sqrt_lt_self h2)
    have h := of_decide_eq_true (span_at hs m hm hm')
    exact (h.resolve_left (not_le.mpr hlt)) (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨hp,h6⟩
    refine ⟨⟨hp.two_le,h6⟩, span_intro ?_⟩
    intro m hm _
    apply decide_eq_true
    exact or_iff_not_imp_left.mpr fun ht hd =>
      (Nat.prime_def_lt'.mp hp).2 m hm (lt_of_not_ge ht) (Nat.dvd_of_mod_eq_zero hd)

private def rowOK (i : ℕ) : Bool :=
  prime600 (table (i+1)).p &&
  span ((table i).p+1) (table (i+1)).p (fun n => !(prime600 n))

private theorem rows : span 0 108 rowOK = true := by decide +kernel

theorem table_prime {i : ℕ} (hi : i < 108) :
    (table (i+1)).p.Prime ∧ (table (i+1)).p ≤ 600 ∧
    ∀ n : ℕ, (table i).p < n → n < (table (i+1)).p → ¬n.Prime := by
  have hr := span_at rows i (Nat.zero_le _) hi
  rw [rowOK, Bool.and_eq_true] at hr
  obtain ⟨h,hgap⟩ := hr
  obtain ⟨hp,h6⟩ := prime600_iff.mp h
  refine ⟨hp,h6,fun n hn hn' hn'' => ?_⟩
  have hnot := span_at hgap n hn hn'
  have hy := prime600_iff.mpr ⟨hn'', hn'.le.trans h6⟩
  change (!prime600 n) = true at hnot
  rw [hy] at hnot
  contradiction

private theorem covered : span 3 601 (fun n => !prime600 n ||
    (List.range 108).any (fun i => (table (i+1)).p == n)) = true := by decide +kernel

theorem table_cover {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (h6 : p ≤ 600) :
    ∃ i < 108, (table (i+1)).p = p := by
  have h := span_at covered p h3 (by omega)
  simpa only [prime600_iff.mpr ⟨hp,h6⟩, Bool.not_true, Bool.false_or, List.any_eq_true,
    List.mem_range, beq_iff_eq] using h

end Erdos708.Slim
