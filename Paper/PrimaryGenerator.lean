import Paper.PrimaryContract

/-! # Moving any coefficient across the tensor modulo the shifted image -/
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

theorem coefficient (o : ∀ x, A x=α • x) {b : K}
    (t : b ∈ Algebra.adjoin ℚ ({α} : Set K)) (x : M) :
    b ⊗ₜ[ℚ] x - (1:K) ⊗ₜ[ℚ] (b • x) ∈ LinearMap.range (offset α A) := by
  induction t using Algebra.adjoin_induction generalizing x with
  | mem a h =>
    obtain rfl : a=α := h
    refine ⟨-((1:K) ⊗ₜ[ℚ] x),?_⟩
    rw [map_neg,offset,LinearMap.sub_apply,baseChange_tmul,LinearMap.smul_apply,
      Module.End.one_apply,o,smul_tmul',smul_eq_mul,mul_one,neg_sub]
  | algebraMap r =>
    have e : algebraMap ℚ K r=r • (1:K) := Algebra.algebraMap_eq_smul_one r
    rw [e,smul_tmul,smul_assoc,one_smul,sub_self]
    exact Submodule.zero_mem _
  | add a b _ _ h w =>
    rw [add_tmul,add_smul,tmul_add,add_sub_add_comm]
    exact Submodule.add_mem _ (h x) (w x)
  | mul a b _ _ h w =>
    have u := (LinearMap.range (offset α A)).smul_mem a (w x)
    rw [smul_sub,smul_tmul',smul_tmul',smul_eq_mul,smul_eq_mul,mul_one] at u
    have q := (LinearMap.range (offset α A)).add_mem u (h (b • x))
    rwa [sub_add_sub_cancel,← mul_smul] at q

theorem contract_kernel (o : ∀ x, A x=α • x)
    (w : Algebra.adjoin ℚ ({α} : Set K)=⊤) (x : K ⊗[ℚ] M)
    (h : contraction K M x=0) : x ∈ LinearMap.range (offset α A) := by
  have t : x - (1 : K) ⊗ₜ[ℚ] (contraction K M x) ∈ LinearMap.range (offset α A) := by
    clear h
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,tmul_zero,sub_zero];exact Submodule.zero_mem _
    | tmul a x => exact coefficient o (b:=a) (by rw [w];exact Algebra.mem_top) x
    | add x y i j =>
      rw [map_add,tmul_add,add_sub_add_comm]
      exact Submodule.add_mem _ i j
  rwa [h,tmul_zero,sub_zero] at t

end WilliamsSSE.Paper.Primary
end
