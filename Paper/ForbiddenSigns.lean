import Paper.ForbiddenCovector

/-! # Endpoint signs, action on the column, and the actual row -/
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

theorem lead (g : Data k) :
    Spec r (word k).val *ᵥ (source g).x = (target g).x := by
  obtain ⟨w,p⟩ := pole
  have e := ((target g).compare g).column p ((source g).valid g) ((target g).valid g)
  rw [L_val,L_val] at e
  rw [finish]
  exact e

theorem row_eq (h : ℝ) (k : ℕ) :
    cov (h^k) ᵥ* Spec h (word k).val = ones := by
  rw [finish,evaluate,backward]

theorem AtRoot.null (e : AtRoot k h) (g : Data k) :
    cov (h^k) ᵥ* Spec h (core (target g)) = 0 := by
  rw [pass e g,← vecMul_vecMul,show (target g).U = U k from rfl,
    evaluate,backward]
  exact e.vanish g

theorem AtRoot.sign (e : AtRoot k h) (g : Data k) :
    SignedTest h (z:S) (target g).D (target g).L (O k) (word k).val
      (leading 1 r (source g).L) (leading 1 r (target g).L) := by
  refine ⟨cov (h^k),e.null g,?_,?_⟩
  · rw [L_val]
    exact positive_pair (e.pos_cov g) (target g).xpos
  · rw [L_val,row_eq]
    exact positive_pair (fun _ => zero_lt_one) (source g).xpos

end WilliamsSSE.Paper.Forbidden
end
