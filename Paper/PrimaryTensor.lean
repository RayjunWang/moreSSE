import Paper.PrimaryDet
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Extending a short exact sequence to the field of one eigenvalue -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Primary
open Module LinearMap TensorProduct
variable {K M H T : Type} [Field K] [Algebra ℚ K]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup T] [Module ℚ T]
  {A U : End ℚ M} {B V : End ℚ H} {C W : End ℚ T}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {α : K}

theorem extend_inj (K : Type) [Field K] [Algebra ℚ K]
    (h : Function.Injective f) : Function.Injective (f.baseChange K) := by
  obtain ⟨i,w⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  have e : (i.baseChange K).comp (f.baseChange K)=LinearMap.id := by
    rw [← baseChange_comp,w,baseChange_id]
  exact Function.LeftInverse.injective (g:=i.baseChange K) fun x => DFunLike.congr_fun e x

theorem Exact.extend (e : Exact f g) (K : Type) [Field K] [Algebra ℚ K] :
    Exact (f.baseChange K) (g.baseChange K) := by
  refine ⟨extend_inj K e.inj,LinearMap.baseChange_surjective K e.onto,?_⟩
  have h : Function.Exact f g := e.mid
  exact lTensor_exact K h e.onto

theorem extend_along (K : Type) [Field K] [Algebra ℚ K] (p : ∀ x, f (A x)=B (f x))
    (x : K ⊗[ℚ] M) : f.baseChange K (A.baseChange K x)=B.baseChange K (f.baseChange K x) := by
  have h : f.comp A=B.comp f := LinearMap.ext p
  have q := congrArg (LinearMap.baseChange K) h
  rw [baseChange_comp,baseChange_comp] at q
  exact DFunLike.congr_fun q x

def offset (α : K) (A : End ℚ M) : End K (K ⊗[ℚ] M) :=
  A.baseChange K - α • 1

theorem offset_along (α : K) (p : ∀ x, f (A x)=B (f x)) (x : K ⊗[ℚ] M) :
    f.baseChange K (offset α A x)=offset α B (f.baseChange K x) := by
  simp only [offset,LinearMap.sub_apply,map_sub,LinearMap.smul_apply,Module.End.one_apply,
    map_smul,extend_along K p]

theorem offset_commutes (α : K) (h : Commute A U) :
    Commute (offset α A) (U.baseChange K) :=
  (show Commute (U.baseChange K) (offset α A) from
    LinearMap.ext (offset_along α (fun x => DFunLike.congr_fun h.eq.symm x))).symm

end WilliamsSSE.Paper.Primary
end
