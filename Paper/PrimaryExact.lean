import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Determinants along exact sequences with prescribed intertwining maps -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Primary
open Module LinearMap
variable {K M H T : Type} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup H] [Module K H]
  [AddCommGroup T] [Module K T]
  {A U : End K M} {B V : End K H} {C W : End K T}
  {f : M →ₗ[K] H} {g : H →ₗ[K] T}

structure Exact (f : M →ₗ[K] H) (g : H →ₗ[K] T) : Prop where
  inj : Function.Injective f
  onto : Function.Surjective g
  mid : ∀ y, g y=0 ↔ ∃ x, f x=y

theorem Exact.zero (e : Exact f g) (x : M) : g (f x)=0 := (e.mid _).mpr ⟨x,rfl⟩

theorem Exact.first (e : Exact f g) :
    ∃ p : M ≃ₗ[K] LinearMap.ker g, ∀ x, (p x).val=f x := by
  let l := f.codRestrict (LinearMap.ker g) (fun x => e.zero x)
  have h : Function.Bijective l := by
    refine ⟨fun x y w => e.inj (congrArg Subtype.val w),?_⟩
    intro y
    obtain ⟨x,r⟩ := (e.mid y.val).mp y.property
    exact ⟨x,Subtype.ext r⟩
  exact ⟨LinearEquiv.ofBijective l h,fun _ => rfl⟩

theorem det_conjugate [FiniteDimensional K M] (e : M ≃ₗ[K] H)
    (h : ∀ x, e (A x)=B (e x)) : LinearMap.det B=LinearMap.det A := by
  rw [← LinearMap.det_conj A e]
  congr 1
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,h,LinearEquiv.apply_symm_apply]

theorem Exact.det [FiniteDimensional K M] [FiniteDimensional K H]
    (e : Exact f g) (p : ∀ x, f (A x)=B (f x)) (q : ∀ x, g (B x)=C (g x)) :
    LinearMap.det B=LinearMap.det A * LinearMap.det C := by
  have r : LinearMap.ker g ≤ (LinearMap.ker g).comap B := by
    intro x h
    change g (B x)=0
    rw [q,LinearMap.mem_ker.mp h,map_zero]
  rw [LinearMap.det_eq_det_mul_det _ _ r]
  congr 1
  · obtain ⟨l,w⟩ := e.first
    apply det_conjugate l
    intro x
    apply Subtype.ext
    change (l (A x)).val=B (l x).val
    rw [w,w,p]
  symm
  apply det_conjugate (g.quotKerEquivOfSurjective e.onto)
  intro x
  obtain ⟨y,rfl⟩ := (LinearMap.ker g).mkQ_surjective x
  exact q y

end WilliamsSSE.Paper.Primary
end
