module
public import Erdos708.BuchstabLimit

@[expose] public section


/-!
Only mean-value secants are needed: dyadic contraction of forward rays,
a global unit budget for variation, and an explicit error at the Euler value.
-/
set_option warningAsError true
namespace Erdos708.Buchstab
noncomputable section

structure Equation (w : ℝ → ℝ) : Prop where
  initial : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → t*w t = 1
  secant : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∃ z : ℝ, u-1 ≤ z ∧ z ≤ v-1 ∧ v*w v - u*w u = (v-u)*w z

namespace Equation
variable {w : ℝ → ℝ} (hw : Equation w)
include hw

/-- Values on the first unit interval determine a barrier for the entire ray. -/
theorem propagate {a c r : ℝ} (ha : 1 ≤ a)
    (band : ∀ x, a ≤ x → x ≤ a+1 → |w x-c| ≤ r)
    {x : ℝ} (hx : a ≤ x) : |w x-c| ≤ r := by
  have go : ∀ n : ℕ, ∀ t : ℝ, a ≤ t → t ≤ a+1+n → |w t-c| ≤ r := by
    intro n
    induction n with
    | zero => simpa using band
    | succ n ih =>
      intro t ht ht'
      let u := a+1+n
      by_cases htu : t ≤ u
      · exact ih t ht htu
      have hu : 2 ≤ u := by unfold u; linarith [(Nat.cast_nonneg (α:=ℝ) n)]
      obtain ⟨z,hz,hz',he⟩ := hw.secant u t hu (le_of_not_ge htu)
      have hb := ih u (by unfold u; linarith [(Nat.cast_nonneg (α:=ℝ) n)]) le_rfl
      have hb' := ih z (by unfold u at hz; linarith [(Nat.cast_nonneg (α:=ℝ) n)])
        (by push_cast at ht'; linarith)
      apply le_of_mul_le_mul_left _ (by linarith : 0 < t)
      have hc : t*(w t-c) = u*(w u-c) + (t-u)*(w z-c) := by linarith
      rw [← abs_of_pos (by linarith : 0 < t), ← abs_mul, abs_of_pos (by linarith : 0 < t), hc]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < u), abs_of_pos (by linarith : 0 < t-u)]
      apply (add_le_add (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ u))
        (mul_le_mul_of_nonneg_left hb' (by linarith : 0 ≤ t-u))).trans
      exact le_of_eq (by ring)
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact go n x hx (by linarith)

theorem shrink {a c r : ℝ} (ha : 1 ≤ a)
    (band : ∀ x, a ≤ x → |w x-c| ≤ r) (x : ℝ) (hx : a+1 ≤ x) :
    |w x - (w (a+1)+c)/2| ≤ r/2 := by
  apply hw.propagate (by linarith : 1 ≤ a+1) _ hx
  intro t ht ht'
  obtain ⟨z,hz,_,he⟩ := hw.secant (a+1) t (by linarith) ht
  have hc : t*(w t - (w (a+1)+c)/2) =
      (a+1-t/2)*(w (a+1)-c) + (t-(a+1))*(w z-c) := by linarith
  have hu := band (a+1) (by linarith)
  have hv := band z (by linarith)
  have hp : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, hc]
  apply (abs_add_le _ _).trans
  have h1 : 0 ≤ a+1-t/2 := by linarith
  have h2 : 0 ≤ t-(a+1) := by linarith
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
  apply (add_le_add (mul_le_mul_of_nonneg_left hu h1)
    (mul_le_mul_of_nonneg_left hv h2)).trans
  exact le_of_eq (by ring)

theorem initial_band (x : ℝ) (hx : 1 ≤ x) : |w x-3/4| ≤ 1/4 := by
  apply hw.propagate (a:=1) le_rfl _ hx
  intro t ht ht'
  have he := hw.initial t ht (by linarith)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (by linarith : 0 < t) <;> linarith

theorem dyadic {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, ∀ x, (n:ℝ) ≤ x → |w x-c| ≤ (1/2:ℝ)^n / 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨3/4,fun x hx => ?_⟩
    norm_num at hx ⊢
    exact hw.initial_band x hx
  | succ n hn ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨(w (n+1)+c)/2,fun x hx => ?_⟩
    push_cast at hx
    rw [pow_succ]
    linarith [hw.shrink (by exact_mod_cast hn : (1:ℝ) ≤ n) hc x hx]

theorem diameter {n : ℕ} (hn : 1 ≤ n)
    {x y : ℝ} (hx : (n:ℝ) ≤ x) (hy : (n:ℝ) ≤ y) :
    |w x-w y| ≤ (1/2:ℝ)^n := by
  obtain ⟨c,hc⟩ := hw.dyadic hn
  have hy' := hc y hy
  rw [abs_sub_comm] at hy'
  linarith [abs_sub_le (w x) c (w y), hc x hx]

theorem increment {k : ℕ} (hk : 1 ≤ k) {u v : ℝ}
    (hu : (k:ℝ)+1 ≤ u) (hv : u ≤ v) :
    |w u-w v| ≤ (v-u)*(1/2:ℝ)^(k+1) := by
  have h2 : 2 ≤ u := by linarith [(by exact_mod_cast hk : (1:ℝ) ≤ k)]
  obtain ⟨z,hz,_,he⟩ := hw.secant u v h2 hv
  have hp : 0 < v := by linarith
  have hd := hw.diameter hk (x:=u) (y:=z) (by linarith) (by linarith)
  have hc : v*(w u-w v) = (v-u)*(w u-w z) := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, hc, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv)]
  apply (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hv)).trans
  rw [pow_succ]
  have h := mul_le_mul_of_nonneg_right (show 2 ≤ v by linarith)
    (mul_nonneg (sub_nonneg.mpr hv) (by positivity : (0:ℝ) ≤ (1/2:ℝ)^k))
  linarith


omit hw in
def cost (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 2 then 1 - w x else
    1 - (2 - (x-(⌊x⌋₊:ℝ))) * (1/2:ℝ)^⌊x⌋₊

theorem cost_cell {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : (n:ℝ) ≤ x) (hx' : x ≤ (n:ℝ)+1) :
    cost w x = 1 - (2 - (x-n))*(1/2:ℝ)^n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold cost
  split
  next h =>
    have h2 : n = 2 := by exact_mod_cast (show (n:ℝ) = 2 by linarith)
    rw [h2, show x = 2 by linarith]
    norm_num
    linarith [hw.initial 2 (by norm_num) le_rfl]
  next h =>
    rcases hx'.eq_or_lt with he|hl
    · have hfloor : ⌊x⌋₊ = n+1 := by
        rw [Nat.floor_eq_iff (by linarith)]
        push_cast
        constructor <;> linarith
      rw [hfloor, pow_succ]
      push_cast
      rw [he]
      ring
    · rw [(Nat.floor_eq_iff (by linarith)).mpr ⟨hx,hl⟩]

theorem cost_local {n : ℕ} (hn : 1 ≤ n) {u v : ℝ}
    (hu : (n:ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ (n:ℝ)+1) :
    |w u - w v| ≤ cost w v - cost w u := by
  rcases hn.eq_or_lt with he|hl
  · subst n
    norm_num at hu hv
    have hb := hw.initial_band v (hu.trans huv)
    have h1 := hw.initial u hu (by linarith)
    have h2 := hw.initial v (by linarith) hv
    have hm : w v ≤ w u := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < u)
      have hp : 0 ≤ w v := by linarith [(abs_le.mp hb).1]
      linarith [mul_le_mul_of_nonneg_right huv hp]
    rw [abs_of_nonneg (sub_nonneg.mpr hm), cost, cost, ite_eq_left hv, ite_eq_left (huv.trans hv)]
    linarith
  · rw [hw.cost_cell hl (hu.trans huv) hv, hw.cost_cell hl hu (huv.trans hv)]
    cases n with
    | zero => omega
    | succ k =>
      have hk : 1 ≤ k := by omega
      push_cast at hu
      apply (hw.increment hk hu huv).trans
      exact le_of_eq (by ring)

theorem cost_interval {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    |w u - w v| ≤ cost w v - cost w u := by
  have go : ∀ n : ℕ, ∀ y : ℝ, u ≤ y → y ≤ (n:ℝ)+1 →
      |w u - w y| ≤ cost w y - cost w u := by
    intro n
    induction n with
    | zero =>
      intro y hy hy'
      apply hw.cost_local (n:=1) le_rfl (by simpa) hy
      norm_num at hy' ⊢
      linarith
    | succ n ih =>
      intro y hy hy'
      by_cases h : ((n+1:ℕ):ℝ) ≤ u
      · exact hw.cost_local (Nat.succ_pos _) h hy hy'
      by_cases h1 : y ≤ ((n+1:ℕ):ℝ)
      · exact ih y hy (by push_cast at h1; exact h1)
      have h2 := ih ((n+1:ℕ):ℝ) (by linarith) (by push_cast; exact le_rfl)
      have h3 := hw.cost_local (Nat.succ_pos n) le_rfl (le_of_not_ge h1) hy'
      apply (abs_sub_le _ (w ((n+1:ℕ):ℝ)) _).trans
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt v
  exact go n v huv (by linarith)

theorem control : Control w (cost w) where
  initial := hw.initial
  bounded x hx := by
    obtain ⟨h,h'⟩ := abs_le.mp (hw.initial_band x hx)
    rw [abs_le]
    constructor <;> linarith
  nonneg x hx := by
    have h := hw.cost_interval (u:=1) le_rfl hx
    have h0 : cost w 1 = 0 := by
      unfold cost
      rw [ite_eq_left (by norm_num : (1:ℝ) ≤ 2)]
      linarith [hw.initial 1 le_rfl (by norm_num)]
    linarith [abs_nonneg (w 1 - w x)]
  budget x hx := by
    unfold cost
    split
    · linarith [(abs_le.mp (hw.initial_band x hx)).1]
    · have hp : 0 ≤ 2 - (x-(⌊x⌋₊:ℝ)) := by linarith [Nat.lt_floor_add_one x]
      exact sub_le_self _ (mul_nonneg hp (by positivity))
  varies _ _ := hw.cost_interval
  secant u v hu hv := by
    obtain ⟨z,hz,hz',he⟩ := hw.secant (u+1) (v+1) (by linarith) (by linarith)
    refine ⟨z, by linarith, by linarith, ?_⟩
    unfold prim
    linarith

theorem euler_ray {κ : ℝ} (hc : EulerValue κ) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : (n:ℝ) ≤ x) : |w x - κ| ≤ (1/2:ℝ)^n := by
  by_contra! h
  obtain ⟨t,ht,hh⟩ := approaches hw.control hc x ((|w x-κ|-(1/2:ℝ)^n)/2) (by linarith)
  linarith [hw.diameter hn hx (hx.trans ht), abs_sub_le (w x) (w t) κ]

end Equation
end
end Erdos708.Buchstab
