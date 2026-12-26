import Paper.PrimarySeparable
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Contraction along the given embedding -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Primary
open Module LinearMap TensorProduct
variable {K M H T : Type} [Field K] [Algebra ℚ K]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup T] [Module ℚ T]
  {A U : End ℚ M} {B V : End ℚ H} {C W : End ℚ T}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {α : K}
variable [Module K M] [IsScalarTower ℚ K M] {u : End K M}

def contraction (K M : Type) [Field K] [Algebra ℚ K] [AddCommGroup M] [Module ℚ M]
    [Module K M] [IsScalarTower ℚ K M] : K ⊗[ℚ] M →ₗ[K] M :=
  (LinearMap.id : M →ₗ[ℚ] M).liftBaseChange K

theorem contract_tmul (a : K) (x : M) : contraction K M (a ⊗ₜ[ℚ] x)=a • x := rfl

theorem contract_along (p : ∀ x, U x=u x) (x : K ⊗[ℚ] M) :
    contraction K M (U.baseChange K x)=u (contraction K M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rw [baseChange_tmul,contract_tmul,contract_tmul,p,map_smul]
  | add x y h q => rw [map_add,map_add,h,q,map_add,map_add]

theorem contract_zero (o : ∀ x, A x=α • x) (x : K ⊗[ℚ] M) :
    contraction K M (offset α A x)=0 := by
  have h : ∀ y, A y=(α • (1 : End K M)) y := o
  rw [offset,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,
    contract_along h,LinearMap.smul_apply,Module.End.one_apply,map_smul,sub_self]

theorem contract_times (o : ∀ x, A x=α • x) (n : ℕ) (x : K ⊗[ℚ] M) :
    contraction K M ((offset α A ^ (n+1)) x)=0 := by
  rw [pow_succ',Module.End.mul_apply,contract_zero o]

end WilliamsSSE.Paper.Primary
end
