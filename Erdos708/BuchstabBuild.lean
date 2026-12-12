module
public import Erdos708.BuchstabPrimitive

@[expose] public section


/-!
Explicit construction by delay strips. A stage recomputes the entire integral
from 2 using the preceding pair. Each pass fixes one further unit forever.
-/
set_option warningAsError true
namespace Erdos708.DelayBuild
open Erdos708.RealPrimitive
open Set Filter
noncomputable section

def start (κ : ℝ) (i : Bool) (t : ℝ) : ℝ :=
  if i then 2 / max t (1/2) - κ else κ

def grow (κ : ℝ) (A : Bool → ℝ → ℝ) (i : Bool) (t : ℝ) : ℝ :=
  if t ≤ 2 then start κ i t
  else (2 * start κ i 2 - (integral (fun u => A (!i) (u-1)) t -
      integral (fun u => A (!i) (u-1)) 2)) / max t 1

def stage (κ : ℝ) : ℕ → Bool → ℝ → ℝ
  | 0 => start κ
  | n+1 => grow κ (stage κ n)

def levelAt (κ : ℝ) (i : Bool) (t : ℝ) : ℝ := stage κ ⌊t⌋₊ i t

theorem start_cont (κ : ℝ) (i : Bool) : Continuous (start κ i) := by
  cases i
  · exact continuous_const
  · exact ((show Continuous (fun _ : ℝ => (2:ℝ)) from continuous_const).div (continuous_id.max (show Continuous (fun _ : ℝ => (1/2:ℝ)) from continuous_const))
      (fun t => ne_of_gt (by linarith [le_max_right t (1/2:ℝ)] : 0 < max t (1/2)))).sub
        continuous_const

theorem grow_cont (κ : ℝ) {A : Bool → ℝ → ℝ} (hA : ∀ i, Continuous (A i))
    (i : Bool) : Continuous (grow κ A i) := by
  apply Continuous.if_le (start_cont κ i) _ continuous_id continuous_const
  · intro t ht
    change t = 2 at ht
    subst t
    norm_num
  · have hc : Continuous (fun u => A (!i) (u-1)) :=
      (hA (!i)).comp (continuous_id.sub continuous_const)
    exact (continuous_const.sub ((integral_continuous hc).sub continuous_const)).div
      (continuous_id.max continuous_const)
      (fun t => ne_of_gt (by linarith [le_max_right t (1:ℝ)] : 0 < max t 1))

theorem stage_cont (κ : ℝ) (n : ℕ) (i : Bool) : Continuous (stage κ n i) := by
  induction n generalizing i with
  | zero => exact start_cont κ i
  | succ n ih => exact grow_cont κ ih i

theorem grow_congr {A B : Bool → ℝ → ℝ} {κ t : ℝ}
    (h : ∀ i s, s ≤ t-1 → A i s = B i s) (i : Bool) :
    grow κ A i t = grow κ B i t := by
  unfold grow
  split
  · rfl
  next ht =>
    have hg : ∀ u : ℝ, 1 ≤ u → u ≤ t →
        integral (fun z => A (!i) (z-1)) u = integral (fun z => B (!i) (z-1)) u :=
      fun u hu hu' => integral_congr hu (fun z hz => h _ _ (by linarith))
    rw [hg t (by linarith) le_rfl, hg 2 (by norm_num) (by linarith)]

theorem steady (κ : ℝ) (n : ℕ) (i : Bool) (t : ℝ) (ht : t ≤ 2+n) :
    stage κ (n+1) i t = stage κ n i t := by
  induction n generalizing i t with
  | zero =>
    have ht' : t ≤ 2 := by simpa using ht
    simp [stage,grow,ht']
  | succ n ih =>
    push_cast at ht
    exact grow_congr (fun j s hs => ih j s (by linarith)) i

theorem fixed (κ : ℝ) {n m : ℕ} (hnm : n ≤ m) (i : Bool) (t : ℝ) (ht : t ≤ 2+n) :
    stage κ m i t = stage κ n i t := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    exact (steady κ m i t (by linarith [(by exact_mod_cast h : (n:ℝ) ≤ m)])).trans ih

theorem at_stage (κ : ℝ) (n : ℕ) (i : Bool) (t : ℝ) (ht : t ≤ 2+n) :
    levelAt κ i t = stage κ n i t := by
  unfold levelAt
  rcases le_total n ⌊t⌋₊ with h|h
  · exact fixed κ h i t ht
  · exact (fixed κ h i t (by linarith [Nat.lt_floor_add_one t])).symm

theorem level_cont (κ : ℝ) (i : Bool) : Continuous (levelAt κ i) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt t
  apply (stage_cont κ n i).continuousAt.congr
  filter_upwards [gt_mem_nhds hn] with s hs
  exact (at_stage κ n i s (by linarith)).symm

theorem level_fixed (κ : ℝ) (i : Bool) (t : ℝ) :
    levelAt κ i t = grow κ (levelAt κ) i t := by
  obtain ⟨n,hn⟩ := exists_nat_gt t
  rw [at_stage κ (n+1) i t (by push_cast; linarith), stage]
  exact grow_congr (fun j s hs => (at_stage κ n j s (by linarith)).symm) i

end
end Erdos708.DelayBuild
