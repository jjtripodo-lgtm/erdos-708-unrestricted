module
public import Erdos708.ClockGrid
public import Erdos708.SlimProfile
public import Erdos708.ClockCorrection

@[expose] public section

set_option warningAsError true

namespace Erdos708.ProductClock
open Erdos708.Slim
noncomputable section

def grid (n : ℕ) : ℝ := (n : ℝ) / 400

theorem Spos : 0 < (S:ℝ) := by norm_num [S]
theorem span_elim {a b n : ℕ} {p : ℕ → Bool}
    (h : span a b p = true) (hl : a ≤ n) (hu : n < b) : p n = true := by
  have elim (m i : ℕ) (hi : i < m)
      (hm : ball (fun j ↦ p (a+j)) m = true) : p (a+i) = true := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [ball,Bool.and_eq_true] at hm
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
      · exact hm.1
      · exact ih hlt hm.2
  simpa [Nat.add_sub_of_le hl] using elim (b-a) (n-a) (by omega) h

theorem round_down (a b : ℕ) (hb : 0 < b) : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem round_up (a b : ℕ) (hb : 0 < b) : (a:ℝ)/b ≤ (up a b:ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  unfold up
  have ht : a ≤ (a+b-1)/b*b := by
    have hlt := Nat.mod_lt (a+b-1) hb
    have hdiv := Nat.mod_add_div (a+b-1) b
    rw [Nat.mul_comm b] at hdiv
    omega
  exact_mod_cast ht

theorem locate {t : ℝ} {k : ℕ} (ht : grid k ≤ t) (ht' : t < 9) :
    ∃ n : ℕ, k ≤ n ∧ n < 3600 ∧ grid n ≤ t ∧ t < grid (n+1) := by
  unfold grid at *
  let n := ⌊400*t⌋₊
  have hz : 0 ≤ (k:ℝ) := by positivity
  have hp : 0 ≤ 400*t := by linarith
  have hk : k ≤ n := (Nat.le_floor (by linarith))
  have hn : (n:ℝ) ≤ 400*t := Nat.floor_le hp
  have hu : 400*t < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have h1 : (n:ℝ) < 3600 := by linarith
  refine ⟨n,hk,by exact_mod_cast h1,by linarith,?_⟩
  push_cast
  linarith

theorem h_grid (n : ℕ) :
    (hd n:ℝ) ≤ S*correction (grid n) ∧ S*correction (grid n) ≤ hu n := by
  have hc : (c:ℝ) = (S:ℝ)*(85/1000) := by norm_num [S,c]
  unfold hd hu
  split
  · rename_i hn
    have hk : grid n ≤ 16/5 := by
      have h1 : (n:ℝ) ≤ 1280 := by exact_mod_cast (show n ≤ 1280 from hn)
      unfold grid
      linarith
    rw [correction_at hk, hc]
    exact ⟨le_rfl,le_rfl⟩
  · rename_i hn
    have hn' : 1280 < n := Nat.lt_of_not_ge hn
    have h1 : 1280 < (n:ℝ) := by exact_mod_cast hn'
    have hk : 16/5 ≤ grid n := by unfold grid; linarith
    have h0 : 0 < n^8 := pow_pos (by omega) _
    have he : S*correction (grid n) =
        ((↑(c*R^8:ℕ)):ℝ)/((↑(n^8:ℕ)):ℝ) := by
      rw [correction_above hk]
      push_cast
      rw [hc]
      have hR : (R:ℝ) = 1280 := by norm_num [R]
      rw [hR]
      unfold grid
      ring
    rw [he]
    exact ⟨round_down _ _ h0,round_up _ _ h0⟩

end
end Erdos708.ProductClock
