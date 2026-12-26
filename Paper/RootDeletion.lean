import Paper.OrbitRoots
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Deleting one eigenvalue, including in the presence of Jordan blocks
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

theorem pencil_product (h : T * P = 0) :
    charmatrix T * charmatrix P = (X : ℂ[X]) • charmatrix (T+P) := by
  let c := (C : ℂ →+* ℂ[X]).mapMatrix (m := I)
  have e : c T * c P = 0 := by rw [← map_mul,h,map_zero]
  change (scalar I X - c T) * (scalar I X - c P) = X • (scalar I X - c (T+P))
  rw [map_add,sub_mul,mul_sub,mul_sub,e,sub_zero,scalar_apply,
    ← smul_one_eq_diagonal,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,one_mul,Matrix.mul_smul,mul_one,smul_sub,smul_add]
  abel

theorem char_product (h : T * P = 0) :
    T.charpoly * P.charpoly = X ^ Fintype.card I * (T+P).charpoly := by
  unfold Matrix.charpoly
  rw [← det_mul,pencil_product h,Matrix.det_smul]

theorem rank_one (h : 0 < Fintype.card I) (u : x ⬝ᵥ y = z) :
    (vecMulVec x y).charpoly = (X - C z) * X ^ (Fintype.card I - 1) := by
  rw [charpoly_vecMulVec,u,smul_eq_C_mul,sub_mul,← pow_succ',Nat.sub_add_cancel h]

theorem char_delete (h : 0 < Fintype.card I) (u : x ⬝ᵥ y = z)
    (e : T * vecMulVec x y = 0) :
    X * (T + vecMulVec x y).charpoly = T.charpoly * (X - C z) := by
  have a := char_product e
  rw [rank_one h u,← mul_assoc] at a
  apply mul_right_cancel₀ (pow_ne_zero (Fintype.card I - 1) (X_ne_zero (R := ℂ)))
  rw [a,mul_right_comm X,← pow_succ',Nat.sub_add_cancel h]

theorem roots_delete (h : 0 < Fintype.card I) (u : x ⬝ᵥ y = z)
    (e : T * vecMulVec x y = 0) :
    ({0} : Multiset ℂ) + (T + vecMulVec x y).charpoly.roots =
      T.charpoly.roots + {z} := by
  have a := congrArg Polynomial.roots (char_delete h u e)
  rw [roots_mul (mul_ne_zero X_ne_zero (charpoly_monic _).ne_zero),
    roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (X_sub_C_ne_zero z)),
    roots_X,roots_X_sub_C] at a
  exact a

end WilliamsSSE.Paper.PeriodEstimate
end
