import Paper.ChartSeries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The matrix geometric inverse for a finite internal graph
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts.FiniteChart
open Williams.Subdivision Matrix Finset
variable {I J K : Type} {u v a b i j n : ℕ}

def internalStep (C : Matrix J J ℕ) : Matrix J J (PowerSeries ℤ) :=
  fun i j => PowerSeries.C (C i j : ℤ)

variable [Fintype J] [DecidableEq J]

def resolvent (C : Matrix J J ℕ) :=
  (1 - (PowerSeries.X : PowerSeries ℤ) • internalStep C)⁻¹

omit [DecidableEq J] in
theorem constant_product (C : Matrix J J ℕ) (g : ℕ → Matrix J K ℕ) (i : J)
    (j : K) (n : ℕ) :
    PowerSeries.coeff n ((internalStep C * series g) i j) = ((C * g n) i j : ℤ) := by
  rw [Matrix.mul_apply,Matrix.mul_apply,map_sum,Nat.cast_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [internalStep,PowerSeries.coeff_C_mul,series_coeff,Nat.cast_mul]

theorem series_equation (C : Matrix J J ℕ) :
    series (fun k => C^k) = 1 +
      (PowerSeries.X : PowerSeries ℤ) • (internalStep C * series (fun k => C^k)) := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  rw [series_coeff,Matrix.add_apply,map_add,Matrix.smul_apply,smul_eq_mul]
  cases n with
  | zero =>
    rw [pow_zero,PowerSeries.coeff_zero_X_mul,add_zero]
    by_cases w : i = j <;> simp [Matrix.one_apply,w]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,constant_product,pow_succ' C]
    by_cases w : i = j <;> simp [Matrix.one_apply,w,PowerSeries.coeff_one]

theorem inverse (C : Matrix J J ℕ) : resolvent C = series (fun k => C^k) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.sub_mul,one_mul,Matrix.smul_mul]
  exact sub_eq_of_eq_add (series_equation C)

end WilliamsSSE.Paper.Cuts.FiniteChart
end
