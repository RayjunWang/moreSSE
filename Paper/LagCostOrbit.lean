import Paper.LagCostPath
import Mathlib.Tactic.Ring

/-! # Affine dependence of the Perron bound on the observation size -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics.Charges

def detCharge (d t a : ℕ) := t^2+(d+a)*t
def span (d a : ℕ) := (d+1)*(d+a+1)
def record (d b : ℕ) :=
  4 + span d b + span d (2*b+1) + span d (detCharge d (d+1) (2*b+1))
def spectrum (d a : ℕ) :=
  2 + (d^4+4*a+2)*d^4 + 2*(d+a+1)
def data (d a b : ℕ) :=
  4*d+4*d*(d+a+1)+2*(d+detCharge d d (2*a+2))+2*d*(2*d+a+1)+b+2
def total (d a b : ℕ) :=
  record d (data d a b)+spectrum d a+(d+a+1)+2

theorem record_cost (d b : ℕ) : Orbit.recordBits d d b = record d b := by
  unfold Orbit.recordBits Orbit.rangeBits Orbit.radBits Orbit.detBits record detCharge span
  ring

theorem spectrum_cost (d a : ℕ) : Orbit.specBits d d a = spectrum d a := by
  unfold Orbit.specBits Orbit.radBits spectrum
  ring

theorem data_cost (d a b : ℕ) :
    Orbit.dataBits d d a b (d+Orbit.detBits d d (a+a+1+0+1)) = data d a b := by
  unfold Orbit.dataBits Orbit.detBits data detCharge
  ring

theorem phase (d a b : ℕ) : Orbit.phaseBits d d a b = total d a b := by
  unfold Orbit.phaseBits Orbit.scalarBits total
  rw [record_cost,spectrum_cost,data_cost]
  unfold Orbit.radBits
  ring

def normal (x : ℕ) := (order x+entry x)*order x
def input (x v : ℕ) := order x+normal x+values x+v

theorem parameters (x v : ℕ) :
    Orbit.parameter (order x) (entry x) (values x+v) =
      total (order x) (normal x) (input x v) := by
  simp only [Orbit.parameter, Orbit.width, Orbit.inputWidth, Orbit.rangeCost,
    Orbit.powered, phase, normal, input, Nat.add_assoc]

theorem linear_parameter (x v : ℕ) :
    total (order x) (normal x) (input x v) = valueU x + valueV x*v := by
  unfold total record spectrum data span detCharge input normal order entry values valueU valueV
  ring

end WilliamsSSE.Paper.ShortLag.Numerics.Charges
