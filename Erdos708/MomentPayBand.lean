module
public import Erdos708.ClockTerminal
public import Erdos708.MomentPayCells

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Delay
open Erdos708.Slim
variable {g f : ℝ → ℝ} {t z y : ℝ}

theorem near_slope (P : Delay g f) (ht : 2 ≤ t)
    (ht' : t ≤ 201/100) : 735/1000 < slope g f false t := by
  have ht0 : 0 < t := by linarith
  rw [slope_eq (i := false) ht]
  apply (lt_div_iff₀ ht0).mpr
  change 735/1000*t < g t + f (t-1)
  have h1 := P.first (t-1) (by linarith) (by linarith)
  rw [P.cap _ (by linarith)] at h1
  have h2 : 198/100 ≤ 2/(t-1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h3 := P.support false 2 t le_rfl ht
  rw [P.slope_top] at h3
  change g 2 ≤ g t + (t-2)*1 at h3
  linarith only [h1,h2,ht',h3]

theorem near_band (P : Delay g f) (ht : 2 ≤ t)
    (ht' : t ≤ 201/100) : 147/100*(t-2) ≤ t*(g 2-g t) := by
  have h1 : g t+735/1000*t ≤ g 2 + 735/1000*2 := by
    apply descent (F := fun u ↦ g u+735/1000*u) ht
    · intro x hx
      refine ⟨735/1000,by norm_num,?_⟩
      intro y hy
      linarith only [P.lower_mono _ _ hy.2]
    · intro x hx
      have h2 := P.near_slope hx.1 (hx.2.le.trans ht')
      obtain ⟨δ,hδ,hg⟩ := P.right false x hx.1 _ (sub_pos.mpr h2)
      obtain ⟨y,hl,hu⟩ := exists_between (lt_min hx.2 (lt_add_of_pos_right x hδ))
      obtain ⟨hu1,hu2⟩ := lt_min_iff.mp hu
      refine ⟨y,⟨hl,hu1.le⟩,?_⟩
      have h3 := hg y ⟨hl,hu2⟩
      rw [sub_sub_cancel] at h3
      change 735/1000*(y-x) ≤ g x-g y at h3
      linarith only [h3]
  linarith only [h1,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (P.lower_mono _ _ ht))]


theorem pay_corner (B : GridBounds g f) {n : ℕ} (hn : 804 ≤ n) (hn' : n < 1241)
    (hk : (kl:ℝ) ≤ S*g 2) (hy : 0 ≤ y) (hy' : y ≤ 1/10)
    (ht : 2+(z+y) ≤ grid (n+1)) :
    294/100*(z/2-z^2/12)+14/10*y ≤ grid n * (g 2-g (grid n)) := by
  have h0 := span_elim pay_pass hn hn'
  unfold payCell at h0
  dsimp only at h0
  have h1 : 1000*n*D1 n + S*(if n < 940 then 1470*(n+1-800)
      else 1225*(n+1-800)+31500) ≤ 1000*n*kl := of_decide_eq_true h0
  have hg : (S:ℝ)*g (grid n) ≤ D1 n := (B.minus _ (by omega)).2
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hg hn0
  have h3 := mul_le_mul_of_nonneg_left hk hn0
  unfold grid at ht
  push_cast at ht
  have h4 := mul_le_mul_of_nonneg_left ht Spos.le
  apply le_of_mul_le_mul_left _ Spos
  rw [show grid n * (g 2-g (grid n)) =
      (n:ℝ)/400 * (g 2-g (grid n)) from rfl]
  split at h1
  · have hcast := (show
        ((↑(1000*n*D1 n + S*(1470*(n+1-800)):ℕ)):ℝ) ≤ (↑(1000*n*kl:ℕ):ℝ)
        from by exact_mod_cast h1)
    rw [Nat.cast_add,Nat.cast_mul S,Nat.cast_mul 1470,
      Nat.cast_sub (by omega : 800 ≤ n+1)] at hcast
    push_cast at hcast
    linarith only [hcast,h2,h3,h4,mul_nonneg Spos.le hy,mul_nonneg Spos.le (sq_nonneg z)]
  · have hcast := (show
        ((↑(1000*n*D1 n + S*(1225*(n+1-800)+31500):ℕ)):ℝ) ≤ (↑(1000*n*kl:ℕ):ℝ)
        from by exact_mod_cast h1)
    rw [Nat.cast_add,Nat.cast_mul S,Nat.cast_add,Nat.cast_mul 1225,
      Nat.cast_sub (by omega : 800 ≤ n+1)] at hcast
    push_cast at hcast
    linarith only [hcast,h2,h3,h4,mul_le_mul_of_nonneg_left hy' Spos.le,
      mul_nonneg Spos.le (sq_nonneg (z-1/2))]

end Erdos708.ProductClock.Delay
