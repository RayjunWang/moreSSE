import Paper.XiColumn
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # A transposition as a scalar quotient of sign minus one -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {K R ι : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι]
  {n m k N i j : ℕ} {a b c d : 𝓞 K}
open Matrix
variable {C D : Matrix ι ι R}

def differenceMap (R : Type) [CommRing R] (x y : ι) : (ι → R) →ₗ[ℤ] R :=
  (LinearMap.proj x : (ι → R) →ₗ[ℤ] R) - (LinearMap.proj y : (ι → R) →ₗ[ℤ] R)

omit [Fintype ι] in
theorem difference_onto {x y : ι} (h : x≠y) : Function.Surjective (differenceMap R x y) := by
  intro r
  refine ⟨Pi.single x r,?_⟩
  change (Pi.single x r : ι → R) x - (Pi.single x r : ι → R) y = r
  rw [Pi.single_eq_same,Pi.single_eq_of_ne h.symm,sub_zero]

theorem swap_fixed {x y : ι} {v : ι → R} (h : differenceMap R x y v=0) :
    operator ((Equiv.swap x y).permMatrix R) v=v := by
  have u : v x=v y := sub_eq_zero.mp h
  rw [operator_apply,permMatrix_mulVec]
  funext j
  by_cases e : j=x
  · rw [e,Function.comp_apply,Equiv.swap_apply_left,u]
  by_cases q : j=y
  · rw [q,Function.comp_apply,Equiv.swap_apply_right,u]
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne e q]

theorem swap_quotient (x y : ι) (v : ι → R) :
    differenceMap R x y (operator ((Equiv.swap x y).permMatrix R) v) =
      (-1 : R) * differenceMap R x y v := by
  rw [operator_apply,permMatrix_mulVec,neg_one_mul]
  change v (Equiv.swap x y x) - v (Equiv.swap x y y) = -(v x - v y)
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right,neg_sub]

end WilliamsSSE.Paper.LatticeCharacter
end
