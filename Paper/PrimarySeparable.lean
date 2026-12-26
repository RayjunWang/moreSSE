import Paper.PrimaryRoot
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Perfect

/-! # The primary kernel is the ordinary eigenspace on a simple time factor -/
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
variable [FiniteDimensional ℚ M]

theorem semisimple (K : Type) [Field K] [Algebra ℚ K]
    (p : Irreducible (minpoly ℚ A)) : Module.End.IsFinitelySemisimple (A.baseChange K) := by
  apply Module.End.isFinitelySemisimple_iff_isSemisimple.mpr
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero _ (extend_minimal K A)
  exact (Polynomial.Separable.map (PerfectField.separable_of_irreducible p)).squarefree

theorem ordinary (h : Irreducible (minpoly ℚ A)) {x : K ⊗[ℚ] M}
    (p : x ∈ space (offset α A)) : offset α A x=0 := by
  have e : x ∈ Module.End.maxGenEigenspace (A.baseChange K) α :=
    (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨_,vanishes p⟩
  rw [(semisimple K h).maxGenEigenspace_eq_eigenspace] at e
  exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp e)

theorem separate (h : Irreducible (minpoly ℚ A)) {x : K ⊗[ℚ] M}
    (p : x ∈ space (offset α A)) (q : x ∈ LinearMap.range (offset α A)) : x=0 := by
  obtain ⟨y,rfl⟩ := q
  exact ordinary h (killed (n:=2) (by rw [pow_two,Module.End.mul_apply];exact ordinary h p))

end WilliamsSSE.Paper.Primary
end
