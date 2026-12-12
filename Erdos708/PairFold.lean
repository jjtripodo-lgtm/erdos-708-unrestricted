module
public import Erdos708.SlimPrimes
public import Erdos708.PairSlim
public import Erdos708.SlimValue

@[expose] public section

set_option warningAsError true
namespace Erdos708.Slim
open Finset Erdos708.Double.Problem Erdos708.ProductClock
open scoped Classical
noncomputable section

variable {N p j z t : ℕ} {B : ℝ} {L : ℝ → ℝ}


set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem odd_covered {q : ℕ} (h : q.Prime) (hl : 3 ≤ q) (hu : q ≤ 600) :
    q ∈ oddPrimes := by
  have hodd : oddPrimes = (List.range 601).filter (fun n ↦ decide (3 ≤ n) && prime600 n) := by
    decide +kernel
  rw [hodd,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by omega,hl,prime600_iff.mpr ⟨h,hu⟩⟩

def foldCost (p j v q : ℕ) :=
  if p < q ∧ 8*loLog q ≤ (j+1)*S then v + up S q else v

theorem sum_fold (a : List ℕ) (v : ℕ) (T : Finset ℕ)
    (h : ∀ q ∈ T, q ∈ a ∧ p < q ∧ 8*loLog q ≤ (j+1)*S) :
    val v + (∑ q ∈ T, (1:ℝ)/q) ≤ val (a.foldl (foldCost p j) v) := by
  induction a generalizing v T with
  | nil =>
    have hh : T = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun q hq ↦ List.not_mem_nil (h q hq).1)
    simp [hh]
  | cons b a ih =>
    rw [List.foldl_cons]
    have hi := ih (foldCost p j v b) (T.erase b) (by
      intro q hq
      obtain ⟨hne,hq⟩ := mem_erase.mp hq
      obtain ⟨hm,hr⟩ := h _ hq
      exact ⟨(List.mem_cons.mp hm).resolve_left hne,hr⟩)
    apply le_trans _ hi
    by_cases hb : b ∈ T
    · have hv := (h b hb).2
      have h1 := val_up S (show 0 < b by omega)
      have he : val S = 1 := div_self S_pos.ne'
      rw [he] at h1
      rw [foldCost,ite_eq_left hv,val_add,←sum_erase_add _ _ hb]
      linarith
    rw [erase_eq_of_notMem hb]
    apply add_le_add_left
    apply val_mono
    unfold foldCost
    split <;> omega

theorem small_fold (h5 : 5 ≤ p)
    (hl : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 600 → val (loLog q) ≤ L q ∧ L q ≤ val (hiLog q)) :
    (∑ q ∈ (Icc (p+1) 600).filter (fun q : ℕ ↦ q.Prime ∧ 8*L q ≤ (j:ℝ)+1), (1:ℝ)/q) ≤
      val (oddPrimes.foldl (foldCost p j) 0) := by
  rw [← zero_add (∑ q ∈ _, _),show (0:ℝ) = val 0 by simp [val]]
  apply sum_fold
  intro q hq
  obtain ⟨hm,hp,hu⟩ := mem_filter.mp hq
  obtain ⟨hgt,hle⟩ := mem_Icc.mp hm
  have h3 : 3 ≤ q := by omega
  refine ⟨odd_covered hp h3 hle,hgt,?_⟩
  have hr := (hl q hp h3 hle).1
  unfold val at hr
  have hd := (div_le_iff₀ S_pos).mp hr
  have hh := mul_le_mul_of_nonneg_right hu S_pos.le
  exact_mod_cast (show 8*(loLog q:ℝ) ≤ ((j:ℝ)+1)*S by linarith)


end
end Erdos708.Slim

