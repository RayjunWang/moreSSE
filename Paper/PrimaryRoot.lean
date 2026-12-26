import Paper.PrimaryField
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Polynomial.Tower

/-! # Annihilating polynomials under extension of scalars -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Primary
open Module LinearMap TensorProduct
variable {K M H T : Type} [Field K] [Algebra ℚ K]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup T] [Module ℚ T]
  {A U : End ℚ M} {B V : End ℚ H} {C W : End ℚ T}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {α : K}
open Polynomial


theorem exponent (α : K) (A : End ℚ M) :
    space (offset α A)=LinearMap.ker ((offset α A)^finrank ℚ M) := by
  rw [space,Module.finrank_baseChange]

theorem extend_minimal (K : Type) [Field K] [Algebra ℚ K] (A : End ℚ M) :
    aeval (A.baseChange K) ((minpoly ℚ A).map (algebraMap ℚ K))=0 := by
  rw [aeval_map_algebraMap]
  let f := Module.End.baseChangeHom ℚ K M
  change aeval (f A) (minpoly ℚ A)=0
  rw [aeval_algHom_apply,minpoly.aeval,map_zero]

theorem zero_of_eigen {x : K ⊗[ℚ] M} (h : offset α A x=0) (q : x≠0) :
    aeval α (minpoly ℚ A)=0 := by
  have e : A.baseChange K x=α • x := sub_eq_zero.mp h
  have t := Module.End.aeval_apply_of_mem_apply_eq_smul
    (p:=(minpoly ℚ A).map (algebraMap ℚ K)) e
  rw [extend_minimal,LinearMap.zero_apply,eval_map,← aeval_def] at t
  exact (smul_eq_zero.mp t.symm).resolve_right q

theorem absent (p : aeval α (minpoly ℚ A) ≠ 0) : space (offset α A)=⊥ := by
  have e : Function.Injective (offset α A) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x q
    by_contra h
    exact p (zero_of_eigen q h)
  have t (n : ℕ) : Function.Injective (offset α A ^ n) := by
    induction n with
    | zero => rw [pow_zero];exact Function.injective_id
    | succ n ih => rw [pow_succ'];exact e.comp ih
  exact LinearMap.ker_eq_bot.mpr (t _)

theorem primaryDet_absent [FiniteDimensional ℚ M] (p : aeval α (minpoly ℚ A)≠0) (h : Commute A U) :
    primaryDet α h=1 := by
  have e : Subsingleton (space (offset α A)) := by rw [absent p];infer_instance
  exact LinearMap.det_eq_one_of_subsingleton _

end WilliamsSSE.Paper.Primary
end
