import Paper.ForbiddenTarget

/-! # Polynomial identities for the full graph comparison -/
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

open Side

def init (k : ℕ) : P := C δ * (z^(2*k) * geom 2 (3*(2*k)))

theorem start_Q (g : Data k) (i j : I) : (source g).Q i j = init k := by
  rw [Side.Q,source_err,zero_add]
  simp [Side.run,Side.amp,init,source]

theorem start_A (g : Data k) (i : I) : (source g).A i = C β * z^(3*N) := by
  rw [Side.A,x_source]

namespace Side
variable (s : Side k)

def col : W := fun i => (s.correction i:S)

theorem composition (i j : I) :
    s.Q i j = -((s.U-1) i j) + (∑ t, s.U i t) * init k + s.correction i * B k := by
  rw [s.split,Q,E,Side.run,amp,map_mul,init,correction,B]
  rw [← square,map_mul]
  have e := geom_d (3*N)
  linear_combination -(C β * C β * s.v i * z^N) * e

theorem entrance (g : Data k) (i : I) : (1 - (z:S)) * s.col i =
    (∑ t, castSeries s.U i t * (source g).L t) - s.L i := by
  have e := congrArg (fun p : P => (p:S)) (s.quotient i)
  rw [mul_assoc (∑ t, s.U i t),Finset.sum_mul] at e
  simp only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_add,Fin.sum_univ_three,d,Polynomial.coe_one] at e
  simp only [col,cast_apply,L,start_A,Polynomial.coe_mul,Fin.sum_univ_three]
  exact e

theorem corner (g : Data k) (i j : I) :
    ((castSeries s.U)*(source g).D) i j - s.col i * O k j = s.D i j := by
  rw [D,mul_sub,mul_one,Matrix.sub_apply,Matrix.mul_apply,D_at,s.composition,
    Matrix.sub_apply,Finset.sum_mul]
  simp only [cast_apply,Matrix.of_apply,start_Q,col,O,Polynomial.coe_mul,
    Polynomial.coe_neg,Polynomial.coe_sub,Polynomial.coe_add,Fin.sum_univ_three]
  have e : (((1:PM) i j):S) = (1:M) i j := by simp [Matrix.one_apply,apply_ite]
  rw [e]
  ring

end Side

end WilliamsSSE.Paper.Forbidden
end
