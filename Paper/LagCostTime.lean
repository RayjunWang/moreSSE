import Paper.LagCostOrbit
import Mathlib.Tactic.Ring

/-! # The two delay charges and their sum -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics.Charges

def waitCost (d u : ℕ) := (10*d+6)*u+16*d+13

theorem wait_time (d u : ℕ) : Orbit.waitingBits u d = waitCost d u := by
  unfold Orbit.waitingBits Orbit.intervalBits Orbit.blockBits Orbit.recoveryBits
    Orbit.feeBits Orbit.inverseBits waitCost
  ring

theorem stage (d u a b r : ℕ) :
    Orbit.timeBits d r (2*d) u a b u = 7*d+2*waitCost d u+3*r+u+a+b+12 := by
  unfold Orbit.timeBits Orbit.exponentBits
  rw [wait_time]
  ring

def longPower (x : ℕ) := (order x+normal x)*(2*order x)

theorem delay (x v : ℕ) :
    Orbit.polynomial (order x) (entry x) (values x+v) = valueA x+valueH x*v := by
  unfold Orbit.polynomial Orbit.stageBits
  rw [stage,parameters,linear_parameter]
  unfold Orbit.width Orbit.inputWidth Orbit.rangeCost Orbit.powered waitCost
    valueA valueH order entry values
  ring

theorem approximation (x : ℕ) :
    Orbit.polynomial (order x) (entry x)
      (values x+(valueb x+valuer x+valuez x+1)) = valueS x :=
  delay x _

theorem lifted_factor (x : ℕ) :
    Orbit.polynomial (order x) (entry x)
      (values x+(valueq x+valuer x)) = valueF x :=
  delay x _

theorem final_sum (x : ℕ) : valueE x =
    ((x+1)^2+x+1)+(2*(values x+valueT x+valueJ x+4)+1)+(2*x+2) := by
  unfold valueE values
  ring

end WilliamsSSE.Paper.ShortLag.Numerics.Charges
