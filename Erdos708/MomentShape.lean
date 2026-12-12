module
public import Erdos708.MomentBasic

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
noncomputable section

structure Terminal (g f h : ℝ → ℝ) (κ : ℝ) : Prop where
  short : ∀ t z b : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ b → b ≤ 1/10 →
    2+(z+b) ≤ t → 294/100*(z/2-z^2/12)+14/10*b ≤ t*(κ-g t)
  long : ∀ t : ℝ, 3 ≤ t → t*(g t+f t) ≤ 615/1000 ∧ t*h t ≤ 28/100
  hcap : ∀ t : ℝ, 0 ≤ h t ∧ h t ≤ 85/1000

/-- x = log p, a = 1/ℓ at the right endpoint. The common residual e
is −.11 on the finite ramp, the actual Chebyshev remainder afterwards.
The same surplus formula serves both bands. -/
structure Endpoint (a x e : ℝ) : Prop where
  large : 639/100 ≤ x
  pos : 0 < a
  high : a ≤ 5/32
  drift : |1/a-x| ≤ 16/100
  err : |e| ≤ 11/100
  band : (1/a-x ≤ 6/100 ∧ x ≤ 20) ∨ 1/a-x ≤ e+25/1000

def extra (x e : ℝ) := (31/100-2*e)/x
def polyHalf (z : ℝ) := z/2-z^2/12

namespace Endpoint
variable {a x e w v : ℝ}

theorem weight (H : Endpoint a x e) :
    975/1000 ≤ a*x ∧ a*x ≤ 1025/1000 := by
  have hs := mul_le_mul (H.drift) H.high H.pos.le (by norm_num)
  have hx : |(1/a-x)*a| ≤ 16/100*(5/32) := by
    rw [abs_mul, abs_of_pos H.pos]
    exact hs
  rw [sub_mul,one_div,inv_mul_cancel₀ H.pos.ne',mul_comm x a] at hx
  constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem extra_range (H : Endpoint a x e) : 0 ≤ extra x e ∧ extra x e ≤ 1/10 := by
  have hx : 0 < x := by linarith only [H.large]
  obtain ⟨hl,hu⟩ := abs_le.mp H.err
  unfold extra
  exact ⟨div_nonneg (by linarith) hx.le,(div_le_iff₀ hx).mpr (by linarith only [hl,H.large])⟩

theorem drift_cost (H : Endpoint a x e) (hv : 2 ≤ v) (hv' : v ≤ 3) :
    v*(1/a-x) ≤ 2*e+185/1000 + 5*a := by
  obtain ⟨hl,hu⟩ := abs_le.mp H.err
  rcases H.band with ⟨hd,hx⟩|hd
  · have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ v by linarith)
    have hz := mul_le_mul_of_nonneg_left hx H.pos.le
    linarith only [hl,hh,hz,H.weight.1,hv']
  · have hh := mul_le_mul_of_nonneg_left hd (show 0 ≤ v by linarith)
    have hy := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hv)
    linarith only [hh,hy,hv',H.pos]

theorem shift (H : Endpoint a x e) (hv : 2 ≤ v) (hv' : v ≤ 3) :
    v + extra x e ≤ phase (v*x+1/2) a := by
  have hx : 0 < x := by linarith only [H.large]
  have h₁ := H.drift_cost hv hv'
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp H.drift).2 H.extra_range.1
  have h₃ : extra x e * x = 31/100-2*e := div_mul_cancel₀ _ hx.ne'
  have h₄ : 16/100 * extra x e ≤ a := by
    apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc,h₃]
    linarith only [(abs_le.mp H.err).1,H.weight.1]
  unfold phase
  rw [←div_le_iff₀' H.pos]
  rw [div_eq_mul_one_div]
  linarith only [h₁,h₂,h₃,h₄,H.pos]

theorem ratio (H : Endpoint a x e) (hw : 2*x ≤ w) :
    89/100*(w+1/2+6*a) ≤ w := by linarith only [H.large,H.high,hw]

theorem long_time (H : Endpoint a x e) (hw : 3*x ≤ w) :
    3 ≤ phase (w+1/2) a := by
  have hs := H.shift (v:=3) (by norm_num) le_rfl
  exact (le_add_of_nonneg_right H.extra_range.1).trans
    (hs.trans (mul_le_mul_of_nonneg_left (by linarith only [hw]) H.pos.le))

end Endpoint
end
end Erdos708.ProductClock.Moment
