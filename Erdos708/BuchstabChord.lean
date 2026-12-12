module
public import Erdos708.BuchstabDelay

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Erdos708.Buchstab
noncomputable section
namespace Equations
variable {g f : ℝ → ℝ} {κ : ℝ} (P : Equations g f κ) (hc : EulerValue κ)
include P hc

theorem slope_after_two (i : Bool) {x : ℝ} (hx : 2 ≤ x) :
    slope g f i x ≤ 1 := by
  have hd := P.delay hc
  cases i
  · exact (hd.slope_mono (i:=false) (t:=2) le_rfl hx).trans hd.slope_top.le
  · have hs : slope g f true 2 ≤ 1 := by
      rw [slope_eq (by change 19/20 ≤ (2:ℝ); norm_num : leftEnd true ≤ 2)]
      change (f 2+g (2-1))/2 ≤ 1
      rw [hd.first 2 (by norm_num) (by norm_num)]
      norm_num
    exact (hd.slope_mono (by change 19/20 ≤ (2:ℝ); norm_num : leftEnd true ≤ 2) hx).trans hs

theorem before_slope (i : Bool) {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    level g f i x - level g f i y ≤ 2*(y-x) := by
  have hd := P.delay hc
  cases i
  · change g x - g y ≤ _
    rcases le_total 2 x with h|h
    · have hs : g x ≤ g y + (y-x)*slope g f false x := hd.support false x y h hy
      linarith [mul_le_mul_of_nonneg_left (P.slope_after_two hc false h) (sub_nonneg.mpr hy)]
    rw [hd.cap x h]
    rcases le_total 2 y with h'|h'
    · have hs : g 2 ≤ g y + (y-2)*slope g f false 2 := hd.support false 2 y le_rfl h'
      rw [hd.slope_top] at hs
      linarith
    rw [hd.cap y h']
    linarith
  · have h1 : leftEnd true ≤ 1 := by norm_num [leftEnd]
    have hs1 : slope g f true 1 = 2 := by
      rw [slope_eq h1]
      change (f 1+g (1-1))/1 = 2
      rw [hd.first 1 (by norm_num) (by norm_num)]
      norm_num
    have hs := hd.support true x y (h1.trans hx) hy
    linarith [mul_le_mul_of_nonneg_left ((hd.slope_mono h1 hx).trans hs1.le) (sub_nonneg.mpr hy)]

omit P hc in
theorem left_two (i : Bool) : leftEnd i ≤ 2 := by cases i <;> norm_num [leftEnd]

theorem slopes_lip (i : Bool) {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    slope g f i x - slope g f i y ≤ 2*(y-x) := by
  have hs (t : ℝ) (ht : 2 ≤ t) : t*slope g f i t = level g f i t + level g f (!i) (t-1) := by
    rw [slope_eq ((left_two i).trans ht), mul_div_cancel₀ _ (by linarith : t ≠ 0)]
  have hu := P.support_line hc i x y ((left_two i).trans hx) hy
  have hv := P.before_slope hc (!i) (x:=x-1) (y:=y-1) (by linarith) (by linarith)
  have hm := mul_le_mul_of_nonneg_left (P.slope_after_two hc i hx) (sub_nonneg.mpr hy)
  have hn := mul_le_mul_of_nonneg_left (P.slope_after_two hc i (hx.trans hy)) (sub_nonneg.mpr hy)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
  linarith [hs x hx,hs y (hx.trans hy),mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hy)]

theorem reverse_line (i : Bool) {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    (y-x)*slope g f i y ≤ level g f i x - level g f i y := by
  have h := (left_two i).trans hx
  obtain ⟨z,hz,hz',he⟩ := P.step i x y h hy
  have h1 := P.active_mono hc h hy
  have h2 : level g f (!i) (y-1) ≤ level g f (!i) z := by
    cases i
    · exact P.active_mono hc (i:=true) (by change 19/20 ≤ z; linarith) hz'
    · exact P.low_mono hc z _ hz'
  have hp : 0 < y := by linarith
  have hs : y*slope g f i y = level g f i y + level g f (!i) (y-1) := by
    rw [slope_eq (h.trans hy), mul_div_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm y (y-x), hs]
  linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sub_nonneg.mpr hy)]

theorem chord_after (i : Bool) {a b t : ℝ} (ha : 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) :
    (b-a)*level g f i t ≤ (b-t)*level g f i a + (t-a)*level g f i b ∧
    (b-t)*level g f i a + (t-a)*level g f i b ≤
      (b-a)*level g f i t + 2*(b-a)*(b-t)*(t-a) := by
  have hs := P.support_line hc i a t ((left_two i).trans ha) hat
  have ht := P.support_line hc i t b ((left_two i).trans (ha.trans hat)) htb
  have hu := P.reverse_line hc i ha hat
  have hv := P.reverse_line hc i (ha.trans hat) htb
  have hm := P.slopes_lip hc i ha (hat.trans htb)
  have h1 := sub_nonneg.mpr hat
  have h2 := sub_nonneg.mpr htb
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu h2, mul_le_mul_of_nonneg_left ht h1]
  · linarith [mul_le_mul_of_nonneg_left hs h2, mul_le_mul_of_nonneg_left hv h1,
      mul_le_mul_of_nonneg_left hm (mul_nonneg h2 h1)]

omit hc in
theorem chord_before (i : Bool) {a b t : ℝ} (ha : 1 ≤ a) (hb : b ≤ 2)
    (hat : a ≤ t) (htb : t ≤ b) :
    (b-a)*level g f i t ≤ (b-t)*level g f i a + (t-a)*level g f i b ∧
    (b-t)*level g f i a + (t-a)*level g f i b ≤
      (b-a)*level g f i t + 2*(b-a)*(b-t)*(t-a) := by
  have h0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hat.trans htb)) (sub_nonneg.mpr htb))
    (sub_nonneg.mpr hat)
  cases i
  · simp only [level, Bool.false_eq_true, ite_false, P.lower a ((hat.trans htb).trans hb),
      P.lower t (htb.trans hb), P.lower b hb]
    constructor <;> linarith
  · have hf (u : ℝ) (hu : a ≤ u) (hu' : u ≤ b) : f u = 2/u - κ := by
      linarith [P.upper u (by linarith) (by linarith)]
    have ah : 0 < a := by linarith
    have th : 0 < t := by linarith
    have bh : 0 < b := by linarith
    have h1 : 1 ≤ a*t*b :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha (ha.trans hat))
        ((ha.trans hat).trans htb)
    have he : (b-t)*f a+(t-a)*f b-(b-a)*f t = 2*(b-a)*(b-t)*(t-a)/(a*t*b) := by
      rw [hf a le_rfl (hat.trans htb), hf b (hat.trans htb) le_rfl, hf t hat htb]
      field_simp
      ring
    have hp : 0 ≤ 2*(b-a)*(b-t)*(t-a) := by linarith
    simp only [level, ite_true]
    constructor
    · linarith [div_nonneg hp (by linarith : 0 ≤ a*t*b)]
    · linarith [div_le_self hp h1]

theorem midpoint (i : Bool) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hcell : b ≤ 2 ∨ 2 ≤ a) :
    0 ≤ level g f i a + level g f i b - 2 * level g f i ((a+b)/2) ∧
    level g f i a + level g f i b - 2 * level g f i ((a+b)/2) ≤ (b-a)^2 := by
  rcases hab.eq_or_lt with he|hl
  · rw [he,show (b+b)/2 = b by ring]
    constructor <;> linarith
  have hat : a ≤ (a+b)/2 := by linarith
  have htb : (a+b)/2 ≤ b := by linarith
  have hs := hcell.elim (fun h => P.chord_before i ha h hat htb)
    (fun h => P.chord_after hc i h hat htb)
  constructor <;> apply le_of_mul_le_mul_left _ (sub_pos.mpr hl) <;> linarith

end Equations
end
end Erdos708.ProductClock
