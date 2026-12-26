import Paper.ForbiddenInside

/-! # Inverse row formula and identification of the polynomial error -/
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
variable {w : Rounding.S}

theorem det_mat (a : ℝ) : (mat a).det = 1 := by
  simp [Matrix.det_fin_three,mat]
  ring

theorem row_inverse (k : ℕ) (h : ℝ) :
    cov (h^k) = ones ᵥ* (Spec h (word k).val)⁻¹ := by
  rw [finish,evaluate]
  have e : IsUnit (mat (h^k)).det := by rw [det_mat]; exact isUnit_one
  calc
    _ = cov (h^k) ᵥ* (mat (h^k) * (mat (h^k))⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ e,vecMul_one]
    _ = _ := by rw [← vecMul_vecMul,backward]

theorem at_r (s : Side k) (i : I) :
    ∑ j, Spec r (castSeries s.U) i j = s.u i := by
  have h := congrArg (Polynomial.eval r) (s.split i)
  simp only [eval_add,eval_mul,eval_C,Fin.sum_univ_three,d,eval_sub,eval_one,eval_z,sub_self,
    zero_mul,add_zero] at h
  simp only [Fin.sum_univ_three,spec_apply,cast_apply,ev_poly]
  exact h

theorem error_formula (s : Side k) (e : (1-(z:S))*w = 1) (i j : I) :
    (s.E i j:S) = -(((s.U-1) i j):S) + PowerSeries.C δ * (z:S)^N *
      ((∑ l, castSeries s.U i l) - PowerSeries.C (∑ l, Spec r (castSeries s.U) i l))*w := by
  have q := congrArg (fun p : P => (p:S)) (s.split i)
  simp only [Fin.sum_univ_three,d,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_sub,Polynomial.coe_one] at q
  rw [at_r,E]
  simp only [Fin.sum_univ_three,cast_apply,q,Polynomial.coe_add,Polynomial.coe_neg,
    Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow]
  linear_combination -(PowerSeries.C δ * (z:S)^N * (s.v i:S)) * e

end WilliamsSSE.Paper.Forbidden
end
