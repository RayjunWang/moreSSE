import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.PowerSeries.Basic

/-! # The matrix geometric series as a right inverse -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.IntegralDet
open Matrix Finset PowerSeries
variable {m n k j l t d N : ℕ}
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ
abbrev PS := PowerSeries ℤ
abbrev Series (m n : ℕ) := Matrix (Fin m) (Fin n) PS

def base (A : Mat m n) : Series m n := A.map PowerSeries.C
def form (A : Mat n n) : Series n n := 1 - (X:PS) • base A

def geo (A : Mat n n) : Series n n :=
  of fun i j => PowerSeries.mk fun d => (A^d) i j

theorem geo_coeff (A : Mat n n) (t : ℕ) (i j : Fin n) :
    coeff t (geo A i j) = (A^t) i j := by rw [geo,of_apply,coeff_mk]

theorem geom_mul (A : Mat n n) : form A * geo A = 1 := by
  rw [form,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro t
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,geo_coeff]
  cases t with
  | zero => simp [coeff_zero_X_mul,Matrix.one_apply]
  | succ t =>
    rw [coeff_succ_X_mul,Matrix.mul_apply,pow_succ',Matrix.mul_apply]
    simp only [map_sum,base,Matrix.map_apply,coeff_C_mul,geo_coeff,sub_self]
    rw [Matrix.one_apply]
    split <;> simp [coeff_one]

theorem product_coeff (R : Mat m n) (A : Mat n n) (T : Mat n k) (t : ℕ) (i : Fin m) (j : Fin k) :
    coeff t ((base R * geo A * base T) i j) = (R * A^t * T) i j := by
  simp only [Matrix.mul_apply,base,Matrix.map_apply,map_sum,coeff_mul_C,coeff_C_mul,geo_coeff]

end WilliamsSSE.Paper.IntegralDet
end
