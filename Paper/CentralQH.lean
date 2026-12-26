import Paper.CentralChar

/-! # The two polynomial units of the quintic example -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField

namespace Model5

def q : ℤ[X] := X^3-2*X^2+X-1
def h : ℤ[X] := X^4-X^3-2*X+1

theorem qh : q*h-X = (X-1)^2 * polynomial g5 := by
  rw [polynomial_eq,q,h]
  ring

theorem fourth : A^4=A2*A2 := by
  rw [← A_pow2,← pow_add]

theorem q_value : aeval (ints A) q = X1 := by
  rw [q,map_sub,map_add,map_sub,map_mul,map_pow,map_pow,aeval_X,map_ofNat,map_one,
    ← ints_pow,← ints_pow,A_pow2,A_pow3]
  decide +kernel

theorem h_value : aeval (ints A) h = Z1 := by
  rw [h,map_add,map_sub,map_sub,map_pow,map_pow,map_mul,aeval_X,map_ofNat,map_one,
    ← ints_pow,← ints_pow,A_pow3,fourth]
  decide +kernel

theorem h_nonneg : aeval (ints A) h = ints ZP1 := by
  rw [h_value]
  decide +kernel

end Model5

end WilliamsSSE.Paper.Central
end
