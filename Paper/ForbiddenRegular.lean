import Paper.ForbiddenLeading

/-! # The exact polynomial remainder certificate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}
open Matrix
local notation "I" => Fin 3
local notation "M" => Matrix I I S
local notation "PM" => Matrix I I P
local notation "G" => (Matrix I I S)ˣ
local notation "W" => I → S
local notation "V" => I → ℝ
local notation "N" => (2*k)

namespace Side
variable (s : Side k)

theorem residual (i j : I) :
    d * s.T i j = -(d * s.Q i j) - s.A i * B k + z^N * C (s.amp i) := by
  rw [s.boundary,T,Matrix.of_apply,Q,run,show 4*N=N+3*N by omega,pow_add]
  have e := geom_d (3*N)
  linear_combination C (s.amp i) * z^N * e

theorem normal :
    PowerSeries.C ((r^N)⁻¹)*PowerSeries.X^N = ((z^N:P):S) := by
  rw [z_pow,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,
    ← inv_pow,show r⁻¹ = 2 by norm_num [r]]

theorem numer :
    divisor r • castSeries s.T =
      (↑(1:P) : S) • numerator r 1 N (z:S) 1 (0:W) s.D s.L (O k) := by
  rw [Polynomial.coe_one,one_smul,numerator,s.L_val,O_val,start_zero,normal,
    Polynomial.coe_one,one_mul,Crossing.cleared]
  apply Matrix.ext
  intro i j
  have e := congrArg (fun p : P => (p:S)) (s.residual i j)
  simp only [Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_neg,Polynomial.coe_mul,
    Polynomial.coe_C] at e
  simp only [Matrix.smul_apply,smul_eq_mul,cast_apply,Matrix.add_apply,Matrix.sub_apply,
    vecMulVec_apply,liftCol,s.D_at,L,O]
  rw [← one_minus,e,d,Polynomial.coe_sub,Polynomial.coe_one,← s.amplitude,map_mul]
  ring

theorem remainder (g : Data k) :
    TestRemainder r R 1 (topError b θ) N (z:S) 1 1 (0:W) s.D s.L (O k) s.T := by
  refine ⟨(by linarith [dp,top]),s.numer,?_⟩
  intro i
  linarith [s.row_norm g i,er_slack g.large,dp,top]

end Side

end WilliamsSSE.Paper.Forbidden
end
