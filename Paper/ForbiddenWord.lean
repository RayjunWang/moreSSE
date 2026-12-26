import Paper.ForbiddenLift

/-! # The displayed word and its elementary factorization -/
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

section
variable {A : Type} [CommRing A]

def mat (t : A) : Matrix I I A :=
  !![1+t^2+t^4,t^3,0; -(t^3),1-t^2,0; 0,0,1]

def up (t : A) : Matrix I I A := transvection 0 1 t
def down (t : A) : Matrix I I A := transvection 1 0 t

theorem formula (t : A) :
    (up (-t) * down (-t)) * (up t * down t) = mat t := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,up,down,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transvection,
      Matrix.one_apply,Matrix.single_apply] <;> ring
end

theorem polynomial_U (k : ℕ) : U k = mat (X^k:P) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [U,block,mat,← pow_mul] <;> ring

theorem realize_U (k : ℕ) :
    castSeries (U k) = mat (PowerSeries.X^k:S) := by
  rw [polynomial_U]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cast_apply,mat]

def above (k : ℕ) : Letter I k := ⟨0,1,by decide,k,le_rfl,false⟩
def below (k : ℕ) : Letter I k := ⟨1,0,by decide,k,le_rfl,false⟩

def word (k : ℕ) : G :=
  ((above k).value*(below k).value)*((above k).value⁻¹*(below k).value⁻¹)

theorem elem (k : ℕ) : Rounding.Elementary k (word k) := by
  have u := Rounding.Elementary.letter (above k)
  have l := Rounding.Elementary.letter (below k)
  exact (u.mul l).mul (u.inv.mul l.inv)

theorem finish (k : ℕ) : (word k).val = castSeries (U k) := by
  rw [realize_U,← formula]
  simp [word,above,below,Letter.value,Letter.param,up,down]

theorem first_step (k : ℕ) : ((below k).value⁻¹).val = down (PowerSeries.X^k:S) := by
  simp [below,Letter.value,Letter.param,down]

end WilliamsSSE.Paper.Forbidden
end
