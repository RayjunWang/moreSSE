import Paper.ForbiddenReturns

/-! # Exact expansion through any requested length -/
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

theorem d_ne : d ≠ 0 := by
  intro e
  have eq := congrArg (Polynomial.eval 0) e
  simp [d,z,series] at eq

theorem extend (l m : ℕ) : geom 2 (l+m) = geom 2 l + z^l * geom 2 m := by
  apply mul_left_cancel₀ d_ne
  rw [mul_add,geom_d,geom_d,mul_left_comm d,geom_d,pow_add]
  ring

theorem expanded (i j : I) (m : ℕ) :
    s.Q i j + geom 2 m * (s.A i * B k) = s.E i j + s.run i (3*N+m) := by
  rw [Q,run,run,extend,s.boundary,show 4*N=N+3*N by omega,pow_add]
  ring

theorem first_terms (i j : I) (m n : ℕ) :
    (s.Q i j).coeff n = if n < 4*N then
      (s.E i j + s.run i (3*N+m)).coeff n else 0 := by
  rw [← s.expanded,s.boundary,mul_comm (geom _ _),mul_assoc,mul_comm (C _)]
  apply Forbidden.trunc _ _ (s.stop_Q i j) n
  rw [Polynomial.coe_mul]
  exact (shifted _ _).mul_right _

theorem full_weight (i j : I) (l n : ℕ) (h : 4*N ≤ n) (h' : n < 4*N+l) :
    (s.Q i j + geom 2 l*(s.A i * B k)).coeff n * r^n = s.amp i := by
  rw [expanded,coeff_add,s.short i j n h,zero_add,s.run_weight i (by omega) (by omega)]

theorem segment (g : Data k) (i j : I) (l n : ℕ) (h : N ≤ n) (h' : n < l) :
    lowMargin b θ ≤ rtn r (schur (geom 2 l:S) s.D s.L (O k)) i j n := by
  have e : (1-schur (geom 2 l:S) s.D s.L (O k)) i j =
      ((s.Q i j + geom 2 l*(s.A i * B k) : P):S) := by
    simp only [schur,Matrix.sub_apply,D_at,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      L,O,Polynomial.coe_add,Polynomial.coe_mul]
    ring
  rw [rtn,wt,e,coeff_coe,expanded]
  exact middle.trans (s.lower g i j h (by omega))

end Side

end WilliamsSSE.Paper.Forbidden
end
