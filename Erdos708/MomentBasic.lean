module
public import Erdos708.ClockDelay

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
noncomputable section

/-- w = log T + 1/2, z = V/κ. -/
def phase (w z : ℝ) := z*(w+6*z)

def bound (g f : ℝ → ℝ) (i : Bool) (K w z : ℝ) : ℝ :=
  z * level g f i (phase w z) +
    z^3 * (correction (phase w z) - K * slope g f (!i) (phase w z - 1))

/-- Raw nonnegativity is used for an inactive lower child. -/
def slot (g f : ℝ → ℝ) (i : Bool) (K w z : ℝ) : ℝ :=
  if !i ∧ phase w z < 2 then z*g 2 else bound g f i K w z

/-- The change of moment is linear in the reciprocal of the clock
variable z. Old endpoint b, derivative q with respect to 1/z. -/
def line (K q b z : ℝ) := K + q*(1/z-1/b)

def transfer (g f : ℝ → ℝ) (Kold Knew a b p x : ℝ) : Prop :=
  ∀ (i : Bool) (w : ℝ), leftEnd i ≤ phase w a →
    bound g f i Kold w b + slot g f (!i) Kold (w-x) b / p ≤ bound g f i Knew w a

end
end Erdos708.ProductClock.Moment
