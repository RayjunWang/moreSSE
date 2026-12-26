import Paper.CentralActed
import Paper.CentralFive
import Paper.CentralSeven

/-! # Both characteristic polynomials and determinants -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable {g : Fin n → ℤ} {R : Type} [CommRing R]

theorem Model5.polynomial_eq :
    polynomial Model5.g5 = X^5-X^4-3*X^2-1 := by
  simp [polynomial,lower,Fin.sum_univ_succ,Model5.g5]
  ring

theorem Model5.both_char :
    (ints Model5.A).charpoly = polynomial Model5.g5 ∧
    (ints Model5.B).charpoly = polynomial Model5.g5 := by
  have a := Model5.cyclic.char (by decide)
  exact ⟨a,by rw [← Model5.crossB,charpoly_mul_comm,Model5.crossA,a]⟩

theorem Model5.det_A : (ints Model5.A).det = 1 := by
  rw [det_eq_sign_charpoly_coeff,Model5.both_char.1,Model5.polynomial_eq,coeff_zero_eq_eval_zero]
  norm_num

theorem Model7.polynomial_eq :
    polynomial Model7.g7 = X^7-23*X^4-28*X^3-33*X^2-17*X+1 := by
  simp [polynomial,lower,Fin.sum_univ_succ,Model7.g7]
  ring

theorem Model7.both_char :
    (ints Model7.A).charpoly = polynomial Model7.g7 ∧
    (ints Model7.B).charpoly = polynomial Model7.g7 := by
  have a := Model7.cyclic.char (by decide)
  exact ⟨a,by rw [← Model7.crossB,charpoly_mul_comm,Model7.crossA,a]⟩

theorem Model7.det_A : (ints Model7.A).det = -1 := by
  rw [det_eq_sign_charpoly_coeff,Model7.both_char.1,Model7.polynomial_eq,coeff_zero_eq_eval_zero]
  norm_num

end WilliamsSSE.Paper.Central
end
