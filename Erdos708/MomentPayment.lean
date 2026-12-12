module
public import Erdos708.MomentPayBand
public import Erdos708.MomentShape

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Erdos708.Slim
variable {g f : ℝ → ℝ}

theorem short_supply (P : Delay g f) (B : GridBounds g f)
    (hk : (kl:ℝ) ≤ S*g 2) (t z b : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1/10) (ht : 2+(z+b) ≤ t) :
    294/100*(z/2-z^2/12)+14/10*b ≤ t*(g 2-g t) := by
  let u := 2+(z+b)
  have hu0 : 2 ≤ u := by unfold u; linarith
  have hu1 : u ≤ 31/10 := by unfold u; linarith
  have ht0 : 0 ≤ t := by linarith
  have hmove {x : ℝ} (hx : 2 ≤ x) (hxt : x ≤ t) : x*(g 2-g x) ≤ t*(g 2-g t) :=
    mul_le_mul hxt (sub_le_sub_left (P.lower_mono _ _ hxt) _)
      (sub_nonneg.mpr (P.lower_mono _ _ hx)) ht0
  rcases le_or_gt u (201/100) with hs|hs
  · apply le_trans _ (hmove hu0 ht)
    have h := P.near_band hu0 hs
    unfold u at h ⊢
    linarith only [h,hb,sq_nonneg z]
  obtain ⟨n,hn,_,hl,hu⟩ := locate
    (show grid 804 ≤ u by norm_num [grid]; linarith) (show u < 9 by linarith)
  have hn' : n < 1241 := by
    by_contra! h
    have h1 : 31/10 < grid n :=
      lt_of_lt_of_le (show 31/10 < grid 1241 by norm_num [grid]) (grid_mono h)
    linarith
  have h2 : 2 ≤ grid n :=
    (show (2:ℝ) ≤ grid 804 by norm_num [grid]).trans (grid_mono hn)
  exact (Delay.pay_corner B hn hn' hk hb hb' hu.le).trans (hmove h2 (hl.trans ht))

theorem payment (P : Delay g f) (B : GridBounds g f) (hk : (kl:ℝ) ≤ S*g 2) :
    Terminal g f correction (g 2) where
  short := short_supply P B hk
  long := fun t ht ↦ ⟨P.three B ht,correction_moment t⟩
  hcap := fun t ↦ ⟨(correction_pos t).le,correction_bound t⟩

end Erdos708.ProductClock.Moment
