import Paper.ForbiddenRoot

/-! # Rank-one calculation of the full four-vertex determinant -/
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

def full (s : Side k) := hub (z:S) s.D s.L (O k)

theorem determinant (g : Data k) : (full (source g)).det = (χ k:S) := by
  obtain ⟨w,u⟩ := pole
  let a := PowerSeries.C δ * (z:S)^N
  have m : Mx (source g) w = minusOuter (fun _ : I => a*w) (fun _ => 1) := by
    rw [minusOuter]
    apply Matrix.ext
    intro i j
    have e := first_return g u.inv i j
    rw [returns,Matrix.sub_apply] at e
    rw [Matrix.sub_apply,vecMulVec_apply,mul_one]
    exact (eq_sub_iff_add_eq).mpr (by rw [← e]; abel)
  rw [full,hub_det u.inv]
  change (1-(z:S)) * (Mx (source g) w).det = _
  rw [m,det_update,dotProduct,Fin.sum_univ_three]
  simp only [χ,d,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_pow,map_mul]
  rw [show PowerSeries.C (3:ℝ) = (3:S) by
    rw [show (3:ℝ)=1+1+1 by norm_num,map_add,map_add,map_one]
    ring]
  unfold a
  linear_combination -(3 * PowerSeries.C δ * (z:S)^N) * u.inv

end WilliamsSSE.Paper.Forbidden
end
