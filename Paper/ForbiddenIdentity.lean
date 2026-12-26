import Paper.ForbiddenCut

/-! # The two identities for the exact return matrices -/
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

theorem pole : ∃ w : S, HubPole r R 1 (z:S) w := by
  obtain ⟨w,e⟩ := (divisor_unit r).exists_right_inv
  refine ⟨w,rp,hrR.le,zero_lt_one,?_,?_,?_⟩
  · rwa [← one_minus,d,Polynomial.coe_sub,Polynomial.coe_one] at e
  · rw [e]
    exact ⟨1,Perron.size_one R⟩
  · rw [e,ev_one,one_mul]

theorem cleared_return (s : Side k) (e : (1-(z:S))*w=1) (i j : I) :
    (1-(z:S)) * returns s w i j =
      ((d*s.E i j + z^N*C (s.amp i) : P):S) := by
  have l := congrArg (fun p : P => (p:S)) (s.residual i j)
  simp only [Side.T,Matrix.of_apply,Polynomial.coe_add,Polynomial.coe_sub,
    Polynomial.coe_neg,Polynomial.coe_mul,d,Polynomial.coe_one] at l
  simp only [returns,Mx,schur,Matrix.sub_apply,D_at,Matrix.smul_apply,smul_eq_mul,
    vecMulVec_apply,L,O,d,Polynomial.coe_add,Polynomial.coe_mul,
    Polynomial.coe_sub,Polynomial.coe_one]
  linear_combination l + (s.A i:S) * (B k:S) * e

theorem representation (s : Side k) (e : (1-(z:S))*w=1) (i j : I) :
    returns s w i j = (s.E i j:S) + (z:S)^N * PowerSeries.C (s.amp i) * w := by
  have h := congrArg (fun x : S => x*w) (cleared_return s e i j)
  simp only [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,
    d,Polynomial.coe_sub,Polynomial.coe_one] at h
  linear_combination h + ((s.E i j:S) - returns s w i j) * e

theorem first_return (g : Data k) (e : (1-(z:S))*w=1) (i j : I) :
    returns (source g) w i j = PowerSeries.C δ * (z:S)^N * w := by
  rw [representation _ e,source_err,Polynomial.coe_zero,zero_add]
  have u : (source g).amp i = δ := by simp [Side.amp,source]
  rw [u,mul_comm ((z:S)^N)]

theorem second_return (g : Data k) (e : (1-(z:S))*w=1) :
    returns (target g) w =
      1 - (word k).val + (word k).val * returns (source g) w := by
  have t := ((target g).compare g).intertwines e
  rw [mul_one] at t
  rw [returns,returns,finish,Matrix.mul_sub,mul_one,← add_sub_assoc,
    sub_add_cancel]
  exact congrArg (fun X : M => 1-X) t.symm

end WilliamsSSE.Paper.Forbidden
end
