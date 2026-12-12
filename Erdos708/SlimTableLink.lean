module
public import Erdos708.SlimInitial
public import Erdos708.SlimPrimes
public import Erdos708.SlimRun

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Erdos708.ProductClock
noncomputable section
variable {L : ℝ → ℝ}

theorem table_transition {i : ℕ} (hi : i < 108) :
    Transition (table i) (table (i+1)) := by
  have h := gridStep_pass i (Nat.zero_le i) hi
  simp only [gridStep,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_,hg,hl,hu,_⟩,ht⟩,_⟩,_⟩,hc⟩ := h
  exact ⟨hg,hl,hu,ht,fun j hj ↦ span_at hc j (Nat.zero_le _) (by omega)⟩


def TableLogs (L : ℝ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 600 → val (loLog p) ≤ L p ∧ L p ≤ val (hiLog p)

theorem interpreted_table (D : LogRules L) (H : TableLogs L) {i : ℕ} (hi : i ≤ 108) :
    Interpreted L (table i) := by
  induction i with
  | zero => exact interpreted_start D
  | succ i ih =>
    have hi' : i < 108 := by omega
    have X := ih hi'.le
    have Y := table_transition hi'
    obtain ⟨hp,h6,hgap⟩ := table_prime hi'
    have hp3 : 3 ≤ (table (i+1)).p := by
      have h2 := Y.grow
      have : 2 ≤ (table i).p := by
        cases i with
        | zero => exact le_refl _
        | succ j => exact (table_prime (by omega : j < 108)).1.two_le
      omega
    have hle := Nat.le_sub_one_of_lt Y.grow
    have he := (skip_gap hle (fun n hn hn' ↦ hgap n hn (by omega))).1
    have hstep := Y.as_step X hp he (D.pos _
      (by exact_mod_cast (show 1 < (table (i+1)).p from hp.one_lt))).le
      (H _ hp hp3 h6).2 (fun _ hT ↦ D.div hT (by exact_mod_cast hp.pos))
    obtain ⟨hl,hh⟩ := Y.density_bounds X hp he
    exact ⟨hl,hh,Envelope.advance hp hstep
      (X.env.skip hle (fun n hn hn' ↦ hgap n hn (by omega)))⟩

end
end Erdos708.Slim
