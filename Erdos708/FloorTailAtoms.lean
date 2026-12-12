module
public import Erdos708.FloorSingle

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 900000
namespace Erdos708.FloorKernels.Block
open Finset
noncomputable section

theorem sum_tail {D : List Row} (hd : good D) (s : ℤ) {t : ℝ} (ht : 300 < t) :
    (s:ℝ)*(sl D*t - value D t) ≤ tail D s := by
  induction D with
  | nil => simp [sl,value,tail]
  | cons r D ih =>
    have h1 := single_tail s (hd r (by simp)) ht
    have h2 := ih fun x hx ↦ hd x (List.mem_cons_of_mem _ hx)
    simp only [sl,value,tail,List.map_cons,List.sum_cons] at h2 ⊢
    linarith only [h1,h2]

theorem atom_tail : TailBound := by
  intro D hd s hs r R f hf hsl t ht
  have hh := sum_tail hd s ht
  have he : 0 ≤ t - floorK 1 t ∧ t - floorK 1 t ≤ 1 := by
    simpa using floor_delta ht (by norm_num : (0:ℝ) < 1)
  have hm : (s:ℝ)*(r-sl D)*(t-floorK 1 t) ≤ 1/4000000 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_mul,abs_of_nonneg he.1]
    have hc := mul_le_mul hs hsl (abs_nonneg _) zero_le_one
    simpa using mul_le_mul hc he.2 he.1 (by norm_num)
  linarith only [hh,hm,hf t ht]


end
end Erdos708.FloorKernels.Block

