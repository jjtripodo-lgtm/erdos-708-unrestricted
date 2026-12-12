module
public import Erdos708.MomentCutoff
public import Erdos708.MomentPayment
public import Erdos708.MomentFull
public import Erdos708.ClockComplete
public import Erdos708.VMarks

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim Erdos708.Double.Problem Erdos708.Elementary
noncomputable section

structure Schedule (L : ℝ → ℝ) (κ : ℝ) (E K : ℕ → ℝ) : Prop where
  start : K 600 = 0
  composite : ∀ n : ℕ, 600 ≤ n → ¬(n+1).Prime → K (n+1) = K n
  prime : ∀ n : ℕ, 600 ≤ n → (n+1).Prime → ∃ q : ℝ,
    Step (K n) q (density (n+1)/κ) (density n/κ) (n+1:ℕ) (L (n+1:ℕ)) ∧
    K (n+1) = line (K n) q (density n/κ) (density (n+1)/κ)
  band : ∀ p : ℕ, 600 < p → p.Prime →
    1/(density p/κ)-L p ≤ 6/100 ∧ L p ≤ 20 ∨
    1/(density p/κ)-L p ≤ E p + 25/1000

variable {L g f : ℝ → ℝ} {κ : ℝ} {E K : ℕ → ℝ}

theorem Schedule.signed (S : Schedule L κ E K) (D : LogRules L) (HL : TableLogs L)
    (hk : (kl:ℝ) ≤ Erdos708.Slim.S*κ ∧ Erdos708.Slim.S*κ ≤ kh)
    (P : KernelProfiles g f κ) {p : ℕ} (hp : 600 ≤ p) :
    CorrectBound g f (fun T ↦ L T + 1/2) (K p) (density p/κ) (error (density p) p) := by
  have hg : g 2 = κ := (P.delay.cap 1 (by norm_num)).symm.trans (P.initial 1 (by norm_num))
  have hp' : 0 < κ := hg ▸ P.delay.lower_pos 2
  refine CorrectBound.sieve (K:=K) (log:=L) hp' hg ?_ S.composite ?_ ?_ hp
  · rw [S.start]
    exact moment_start D HL hk P.minus P.plus P.initial P.grid P.delay
  · intro n h h'
    obtain ⟨q,step,hq⟩ := S.prime n h h'
    rw [hq]
    exact ⟨step.args _ ⟨le_rfl,step.order⟩,step.transfer_of_grid P.delay P.grid⟩
  · intro r _ hr T hT
    rw [D.div hT (show (0:ℝ) < r by exact_mod_cast hr.pos)]
    ring

theorem Schedule.endpoint (S : Schedule L κ E K) (D : LogRules L)
    (J : Recip.LocalLogs L) (I : Counts L E) {p : ℕ} (hp : 600 < p) (hp' : p.Prime) :
    0 ≤ K p ∧ Endpoint (density p/κ) (L p) (E p) := by
  have hlog : 639/100 ≤ L p := by
    have h : (639:ℝ)/100 ≤ L (600:ℕ) := by
      simpa using J.low (n:=600) (a:=639) (b:=100) (by decide) (by decide) (by decide) (by decide +kernel)
    exact h.trans (D.mono (by norm_num) (by exact_mod_cast hp.le))
  cases p with
  | zero => omega
  | succ n =>
    obtain ⟨q,step,hq⟩ := S.prime n (by omega) hp'
    have args := step.args _ ⟨le_rfl,step.order⟩
    rw [hq]
    exact ⟨(step.range _ ⟨le_rfl,step.order⟩).1,hlog,args.pos,args.bound,args.range,
      I.bound _ (by omega),S.band _ hp hp'⟩

theorem rough_from_schedule (D : LogRules L) (J : Recip.LocalLogs L)
    (I : Counts L E) (A : Schedule L κ E K) (P : KernelProfiles g f κ)
    (hk : (kl:ℝ) ≤ S*κ ∧ S*κ ≤ kh) : RoughComparison := by
  have hl : TableLogs L := fun _ _ h3 h6 ↦ J _ (by omega) (by omega)
  intro p hp N hw z
  rcases le_or_gt p 600 with h|h
  · exact small_cutoff D I hl hp h hw z
  obtain ⟨hn,hr⟩ := A.endpoint D J I h hp
  have hg : g 2 = κ := (P.delay.cap 1 (by norm_num)).symm.trans (P.initial 1 (by norm_num))
  have ht : Terminal g f correction κ := by
    rw [←hg] at hk ⊢
    exact payment P.delay P.grid hk.1
  exact large_cutoff D I P.delay ht hn (hg ▸ P.delay.lower_pos 2) hr le_rfl
    (A.signed D hl hk P h.le) hp h hw z

end
end Erdos708.ProductClock.Moment
