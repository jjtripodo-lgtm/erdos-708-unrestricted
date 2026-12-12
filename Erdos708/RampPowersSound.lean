module
public import Erdos708.RampStampMoment

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 900000
namespace Erdos708.ElementaryRamp
open Finset FloorKernels ArithmeticFunction
noncomputable section

def Stamps (s t : RawState) (r d : ℝ) : Prop :=
  (t.rlo:ℝ) ≤ s.rlo+r ∧ (s.rhi:ℝ)+r ≤ t.rhi ∧
  (t.dlo:ℝ) ≤ s.dlo+d ∧ (s.dhi:ℝ)+d ≤ t.dhi

theorem Stamps.trans {s t u : RawState} {r d r' d' : ℝ}
    (h : Stamps s t r d) (h' : Stamps t u r' d') :
    Stamps s u (r+r') (d+d') := by
  unfold Stamps at *
  exact ⟨by linarith [h.1,h'.1],by linarith [h.2.1,h'.2.1],
    by linarith [h.2.2.1,h'.2.2.1], by linarith [h.2.2.2,h'.2.2.2]⟩

def total (f : ℕ → ℕ → ℝ) (p a k : ℕ) :=
  ∑ e ∈ Ico a (a+k), if p^e ≤ limit then f p (p^e) else 0

theorem total_first (f : ℕ → ℕ → ℝ) (p a k : ℕ) (hq : p^a ≤ limit) :
    total f p a (k+1) = f p (p^a) + total f p (a+1) k := by
  have hs : Ico a (a+(k+1)) = insert a (Ico (a+1) (a+1+k)) := by
    ext
    simp only [mem_Ico,mem_insert]
    omega
  unfold total
  rw [hs,sum_insert (by simp), ite_eq_left hq]

theorem total_last (f : ℕ → ℕ → ℝ) {p a : ℕ} (k : ℕ)
    (hp : 1 ≤ p) (hq : limit < p^a) : total f p a k = 0 := by
  apply sum_eq_zero
  intro e he
  exact ite_eq_right (not_le_of_gt (hq.trans_le (Nat.pow_le_pow_right hp (mem_Ico.mp he).1)))

theorem powers_sound (h : StampLogs) {p : ℕ} (hp : 1 ≤ p) (hpl : p ≤ limit)
    (s : RawState) (a k : ℕ) :
    Stamps s (addPowers p (logLo p) (logHi p) k a (p^a) s)
      (total massR p a k) (total massD p a k) := by
  induction k generalizing s a with
  | zero => simp [Stamps,addPowers,total]
  | succ k ih =>
    rw [addPowers]
    split
    · rename_i hq
      rw [total_last _ _ hp hq,total_last _ _ hp hq]
      simp [Stamps]
    rename_i hq
    have hq' := not_lt.mp hq
    rw [total_first _ _ _ _ hq',total_first _ _ _ _ hq',←pow_succ]
    refine Stamps.trans ?_ (ih _ _)
    have hr := stamp_r h hp hpl (pow_pos hp a)
    have hd := stamp_d h hp hpl hq'
    simp only [Stamps,Nat.cast_add]
    exact ⟨add_le_add le_rfl hr.1,add_le_add le_rfl hr.2,
      add_le_add le_rfl hd.1,add_le_add le_rfl hd.2⟩


end
end Erdos708.ElementaryRamp

