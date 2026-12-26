import Paper.LatticeRaise
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Integral endomorphisms certified by a stable full lattice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {K M H : Type} [Field K] [AddCommGroup M] [AddCommGroup H]
  {n m k N : ℕ} {v : SG.Vector N} {s : System M k} {r : System H k}

theorem along_integer {f : H →ₗ[ℤ] M} {A : End ℤ H} {B : End ℤ M}
    (h : ∀ x, f (A x)=B (f x)) (p : ℤ[X]) (x : H) :
    f (aeval A p x)=aeval B p (f x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hp,hq]
  | monomial n d =>
    rw [aeval_monomial,aeval_monomial]
    change f (d • ((A^n) x))=d • ((B^n) (f x))
    rw [map_smul,power_along h]

theorem integral_along [Module.Free ℤ H] [Module.Finite ℤ H] [Module.IsTorsionFree ℤ M]
    {f : H →ₗ[ℤ] M} {A : End ℤ H} {B : End ℤ M}
    (h : ∀ x, f (A x)=B (f x)) (g : Full f) : IsIntegral ℤ B := by
  obtain ⟨p,u,e⟩ := LinearMap.isIntegral A
  refine ⟨p,u,LinearMap.ext fun y => ?_⟩
  obtain ⟨d,z,x,t⟩ := g y
  change aeval A p=0 at e
  have w := along_integer h p x
  rw [e,LinearMap.zero_apply,map_zero,t,map_smul] at w
  exact (smul_eq_zero.mp w.symm).resolve_left z

theorem Measured.integral [Module.IsTorsionFree ℤ M] (h : Measured s N v) :
    IsIntegral ℤ s.A ∧ IsIntegral ℤ s.U ∧ IsIntegral ℤ s.V := by
  obtain @⟨L,_,_,_,b,f,q,e,z⟩ := h
  exact ⟨integral_along q.time z,integral_along q.up z,integral_along q.down z⟩

variable [Module K M]

def restrictRing (K M : Type) [Field K] [AddCommGroup M] [Module K M] :
    End K M →+* End ℤ M where
  toFun u := u.restrictScalars ℤ
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem integral_lift {A : End ℤ M} {u : End K M} (p : IsIntegral ℤ A)
    (h : ∀ x, A x=u x) : IsIntegral ℤ u := by
  let f := (restrictRing K M).toIntAlgHom
  have e : f u=A := LinearMap.ext fun x => (h x).symm
  have q : Function.Injective f := fun _ _ t => LinearMap.ext fun x => DFunLike.congr_fun t x
  exact (isIntegral_algHom_iff f q).mp (e.symm ▸ p)

end WilliamsSSE.Paper.LatticeCharacter
end
