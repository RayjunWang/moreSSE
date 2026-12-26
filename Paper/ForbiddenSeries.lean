import Paper.ForbiddenRowInverse

/-! # Integral source series and the exact polynomial reciprocal prefix -/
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

theorem reciprocal_prefix (e : (1-(z:S))*w=1) (l : ℕ) :
    PowerSeries.trunc l w = geom 2 l := by
  ext i
  rw [PowerSeries.coeff_trunc,inverse_coeff e,geom_at]

theorem integral_source (g : Data k) (e : (1-(z:S))*w=1) (i j : I) :
    Rounding.Integral (returns (source g) w i j) := by
  have hi : Rounding.Integral w := by
    apply Rounding.Integral.ofCoeff
    intro n
    refine ⟨(2:ℤ)^n,?_⟩
    rw [inverse_coeff e]
    norm_cast
  have l := g.large
  have t : IP ((C δ * z^N:P):S) := Whole.delta (by omega)
  rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_C] at t
  rw [first_return g e]
  exact t.int.mul hi

end WilliamsSSE.Paper.Forbidden
end
