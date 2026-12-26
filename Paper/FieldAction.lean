import Paper.FieldAtom
import Mathlib.RingTheory.Adjoin.PowerBasis

/-! # The time field acts on each simple rational factor -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}

variable [Field K] [Algebra ℚ K] {α : K}

theorem linear_over [Module K M] (b : PowerBasis ℚ K)
    (t : ∀ x, s.time x=b.gen • x) (F : K →ₐ[ℚ] End ℚ M)
    (q : ∀ a x, F a x=a • x) {U : End ℚ M} (h : Commute s.time U) :
    ∃ u : End K M, ∀ x, U x=u x := by
  have e : F b.gen=s.time := LinearMap.ext fun x => (q b.gen x).trans (t x).symm
  have l (a : K) (x : M) : U (a • x)=a • U x := by
    rw [← q,← q]
    obtain ⟨p,rfl⟩ := b.exists_eq_aeval' a
    rw [← aeval_algHom_apply,e]
    exact DFunLike.congr_fun (polynomial_commutes h p).eq.symm x
  exact ⟨{ toFun := U
           map_add' := map_add U
           map_smul' := l },fun _ => rfl⟩

theorem field_action (w : Algebra.adjoin ℚ ({α} : Set K)=⊤)
    (q : IsIntegral ℚ α) (p : minpoly ℚ α=minpoly ℚ s.time) :
    ∃ (_ : Module K M) (u y : End K M), (∀ x, s.A x=α • x) ∧
      (∀ x, s.U x=u x) ∧ ∀ x, s.V x=y x := by
  let b := PowerBasis.ofAdjoinEqTop q w
  have t : b.gen=α := PowerBasis.ofAdjoinEqTop_gen q w
  have h : aeval s.time (minpoly ℚ b.gen)=0 := by rw [t,p,minpoly.aeval]
  let F := b.lift s.time h
  have e : F b.gen=s.time := b.lift_gen _ _
  let : Module K M := Module.compHom M F.toRingHom
  have r (a : K) (x : M) : F a x=a • x := rfl
  have o (x : M) : s.time x=b.gen • x := by rw [← e,r]
  obtain ⟨u,g⟩ := linear_over b o F r s.commute_up
  obtain ⟨y,i⟩ := linear_over b o F r s.commute_down
  rw [t] at o
  exact ⟨inferInstance,u,y,o,g,i⟩

end WilliamsSSE.Paper.LatticeCharacter
end
