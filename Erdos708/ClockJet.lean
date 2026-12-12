module
public import Erdos708.ClockRightLimit

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Set
noncomputable section
namespace Jet
variable {F G : ℝ → ℝ} {x d e : ℝ}

theorem congr (P : Jet F x d) (he : ∀ y, x ≤ y → G y = F y) : Jet G x d := by
  apply RL.congr P
  intro y hy
  rw [rate,rate,he y hy.le,he x le_rfl]

theorem local_eq (P : Jet F x d) {r : ℝ} (hr : x < r)
    (he : ∀ y ∈ Ico x r, G y = F y) : Jet G x d := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := P ε hε
  refine ⟨min δ (r-x),lt_min hδ (sub_pos.mpr hr),fun y hy ↦ ?_⟩
  have hy1 : y < r := by linarith only [hy.2,min_le_right δ (r-x)]
  rw [rate, he y ⟨hy.1.le,hy1⟩,he x ⟨le_rfl,hr⟩]
  exact h y ⟨hy.1,by linarith only [hy.2,min_le_left δ (r-x)]⟩

theorem constant (x k : ℝ) : Jet (fun _ ↦ k) x 0 := by
  apply RL.congr (RL.constant x 0)
  intro y _
  simp [rate]

theorem identity (x : ℝ) : Jet (fun y ↦ y) x 1 := by
  apply RL.congr (RL.constant x 1)
  intro y h
  exact div_self (sub_pos.mpr h).ne'

theorem add (P : Jet F x d) (Q : Jet G x e) : Jet (fun y ↦ F y+G y) x (d+e) := by
  apply RL.congr (RL.add P Q)
  intro y _
  unfold rate
  ring

theorem sub (P : Jet F x d) (Q : Jet G x e) : Jet (fun y ↦ F y-G y) x (d-e) := by
  rw [sub_eq_add_neg d e]
  apply RL.congr (RL.add P (RL.neg Q))
  intro y _
  unfold rate
  ring

theorem lim (P : Jet F x d) : RL F x (F x) := by
  have h1 := RL.add (RL.identity x) (RL.constant x (-x))
  rw [add_neg_cancel] at h1
  have h2 := RL.add (RL.mul P h1) (RL.constant x (F x))
  rw [mul_zero,zero_add] at h2
  apply h2.congr
  intro y hy
  unfold rate
  rw [←sub_eq_add_neg,div_mul_cancel₀ _ (sub_pos.mpr hy).ne',sub_add_cancel]

theorem mul (P : Jet F x d) (Q : Jet G x e) :
    Jet (fun y ↦ F y*G y) x (d*G x+F x*e) := by
  apply RL.congr (RL.add (RL.mul P Q.lim) (RL.mul (RL.constant _ (F x)) Q))
  intro y _
  unfold rate
  ring

theorem reciprocal (hx : 0 < x) : Jet (fun y ↦ 1/y) x (-1/x^2) := by
  have h := RL.neg (RL.mul (RL.reciprocal hx) (RL.constant x (1/x)))
  rw [show -(1/x*(1/x))= -1/x^2 by ring] at h
  apply h.congr
  intro y hy
  have hy' := hx.trans hy
  unfold rate
  have hd := sub_pos.mpr hy
  field_simp
  ring

theorem comp (P : Jet F (G x) d) (Q : Jet G x e) (h : ∀ y, x < y → G x < G y) :
    Jet (fun y ↦ F (G y)) x (d*e) := by
  apply RL.congr (RL.mul (RL.comp P Q.lim h) Q)
  intro y hy
  unfold rate
  have hd := sub_pos.mpr (h y hy)
  rw [←mul_div_assoc,div_mul_cancel₀ _ hd.ne']

theorem decreases (P : Jet F x d) (hd : d < 0) {b : ℝ} (hb : x < b) :
    ∃ y ∈ Ioc x b, F y ≤ F x := by
  obtain ⟨δ,hδ,h⟩ := P _ (neg_pos.mpr hd)
  obtain ⟨y,hy,hu⟩ := exists_between (lt_min hb (lt_add_of_pos_right x hδ))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hu
  have h3 := (abs_le.mp (h y ⟨hy,h2⟩)).2
  have h4 : rate F x y ≤ 0 := by linarith only [h3]
  unfold rate at h4
  refine ⟨y,⟨hy,h1.le⟩,?_⟩
  linarith only [(div_le_iff₀ (sub_pos.mpr hy)).mp h4]

end Jet
end
end Erdos708.ProductClock
