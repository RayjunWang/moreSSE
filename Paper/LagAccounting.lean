import Paper.LagDisplay
import Mathlib.Tactic.Ring

/-! # Collecting the elementary height estimates in the lag bound -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Numerics.Charges

def order (x : ℕ) := 2*x
def entry (x : ℕ) := (2*x+1)*(x+1)
def power (x n : ℕ) := (order x+entry x+1)*n
def exponent (x : ℕ) := power x (2*(values x+1)+1)
def coeff (n t : ℕ) := 1+n*(n+t+3)
def inverse (n t : ℕ) := 2*n+(n+t)*n
def solve (n r t : ℕ) := n+3*r+2*r*(r+t)+t+1

theorem inverse_cost (n t : ℕ) : Pivot.inverseBits n t = inverse n t := by
  unfold Pivot.inverseBits inverse
  ring

theorem solution_cost (n r t : ℕ) : Elimination.smallBits n r t 0 = solve n r t := by
  unfold Elimination.smallBits Elimination.costBits Elimination.sizeBits Pivot.inverseBits solve
  ring

theorem coefficient (n t w : ℕ) : StableOrder.coeffBits n t w = coeff n t+w := by
  unfold StableOrder.coeffBits Forms.gridBits coeff
  ring

variable (x : ℕ)
theorem trimmed : trimBits x x = entry x := by
  unfold trimBits StableOrder.powerBits entry
  ring

theorem minor : valuej x = (order x+exponent x)*order x := by
  unfold valuej exponent power order entry values
  ring

theorem projection : valuep x = 3*order x+entry x+2*power x (values x+1) +
    inverse (order x) (exponent x) := by
  unfold valuep inverse exponent power order entry values
  ring

theorem basis : valueB x = values x+valuej x+
    solve (values x) (2*values x) (2*(order x+entry x)+2) := by
  unfold valueB solve values order entry
  ring

theorem table : valuea x = coeff (values x) (valueB x)+order x+2*valueB x := by
  unfold valuea coeff order
  ring

theorem endpoints : valueb x = coeff (values x) (valueB x)+order x+valuep x := by
  unfold valueb coeff order
  ring

theorem kernel : valuem x = solve (values x) (values x) (valuev x) := by
  unfold valuem solve
  ring

theorem section_cost : valuel x = values x+valuem x+
    (2*values x+inverse (values x) (valuev x)+(values x+valuev x))+1 := by
  unfold valuel valuem inverse
  ring

theorem quotient_table : valuec x = coeff (values x) (values x+valuev x) +
    valuev x+(2*values x+2*valuel x+valuea x) := by
  unfold valuec coeff
  ring

theorem quotient_endpoints : valued x = coeff (values x) (values x+valuev x) +
    valuev x+valueb x := by
  unfold valued coeff
  ring

end WilliamsSSE.Paper.ShortLag.Numerics.Charges
