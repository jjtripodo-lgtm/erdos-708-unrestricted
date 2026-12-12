module
public import Erdos708.StampLarge
public import Erdos708.StampInvariant
public import Erdos708.EPCounts
public import Erdos708.MomentOffset
public import Erdos708.SlimPrimeLog
public import Erdos708.RampLogCertificate

@[expose] public section


set_option warningAsError true
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp Erdos708.FloorKernels Erdos708.ElementaryPi
open Erdos708.ProductClock.Recip Finset ArithmeticFunction
noncomputable section

theorem counts_of_window {γ : ℝ} (C : FloorCertificate Real.log γ)
    (J : SmallCounts Real.log) (log1000 : 65/10 ≤ Real.log 1000)
    (F : ∀ n : ℕ, 41 ≤ n → n ≤ 250000 → Window γ n) :
    Erdos708.Elementary.Counts Real.log (center γ) := by
  constructor
  · intro n hn
    rcases lt_or_ge n 41 with h|h
    · linarith only [J.tiny n hn (by omega),Nat.cast_nonneg (α:=ℝ) n]
    rw [pc_eq]
    rcases le_total n 250000 with hu|hu
    · exact (F _ h hu).2.1
    exact (large_upper C log1000 (fun m hm hm' ↦ (F m (by omega) hm').2.1)
      (by omega : 1000 ≤ n)).2
  · intro n hn
    rcases lt_or_ge n 41 with h|h
    · linarith only [J.low n hn (by omega),Nat.cast_nonneg (α:=ℝ) n]
    rw [pc_eq]
    rcases le_total n 250000 with hu|hu
    · exact (F _ h hu).2.2
    change 9/10*n ≤ budget n
    linarith only [(psi_band C hu).1,psi_le (by omega : 0 < n),Nat.cast_nonneg (α:=ℝ) n]
  · intro n hn
    rcases le_total n 250000 with hu|hu
    · exact (F _ hn hu).1
    have he := (mangoldt_floor C (X:=(n:ℝ)) (by exact_mod_cast hu)).1
    simp only [E,rows,Nat.floor_natCast] at he
    unfold center total
    linarith only [he]
  · exact Erdos708.Elementary.weights («Λ» := vonMangoldt) (γ := γ)
      (fun _ ↦ vonMangoldt_nonneg) (fun _ hp ↦ vonMangoldt_apply_prime hp) (fun _ _ ↦ rfl)


theorem center_eq (γ : ℝ) : center γ = ProductClock.Moment.Signed vonMangoldt γ := by
  funext n
  simp only [center,total,ProductClock.Moment.Signed,E,rows,Nat.floor_natCast]

theorem counts_of_trace {γ : ℝ} {rs : List Mark} {t : State}
    (C : FloorCertificate Real.log γ) (hg : 57/100 ≤ γ ∧ γ ≤ 58/100)
    (H : run initial rs = (t,true)) (ht : t.size = 22191) (hf : covers t limit = true) :
    Erdos708.Elementary.Counts Real.log (ProductClock.Moment.Signed vonMangoldt γ) := by
  rw [←center_eq]
  refine counts_of_window C actual_log_facts.smallCounts (by linarith only [log1000_digits.1]) ?_
  intro n hn hu
  exact locate actual_log_enclosure hg initial_ok H hf
    (fun _ _ hb hp ↦ full H ht hb hp) hn (show 1 ≤ n by omega) hu

end
end Erdos708.Stamps
