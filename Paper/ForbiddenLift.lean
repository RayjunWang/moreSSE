import Paper.ForbiddenProduct

/-! # The full block equation over integral polynomials -/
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

theorem bottom : lowerBlock (1:M) 0 = 1 := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [lowerBlock,Matrix.one_apply]

theorem compare (g : Data k) :
    Lifted (z:S) (source g).D s.D (source g).L (O k) s.L (O k)
      (castSeries s.U) 1 s.col 0 := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    cases i with
    | none =>
      cases j with
      | none => exact IP.one
      | some j => exact IP.zero
    | some i =>
      cases j with
      | none => exact s.shift_int g i
      | some j => exact s.integer i j
  · rw [bottom]
    exact PolynomialMatrix.one
  rw [bottom,mul_one]
  apply Matrix.ext
  intro i j
  cases i with
  | none =>
    cases j <;> simp [Matrix.mul_apply,Fintype.sum_option,Crossing.upper,hub]
  | some i =>
    cases j with
    | none =>
      simp [Matrix.mul_apply,Fintype.sum_option,Crossing.upper,hub]
      linear_combination s.entrance g i
    | some j =>
      have u := s.corner g i j
      rw [Matrix.mul_apply] at u
      simp [Matrix.mul_apply,Fintype.sum_option,Crossing.upper,hub]
      linear_combination u

end Side

end WilliamsSSE.Paper.Forbidden
end
