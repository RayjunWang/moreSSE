import Paper.ArrowPair

/-!
# The actual map of polynomial cokernels
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PresentationArrow
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence Williams.Congruence.Slots
open WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ} {k : ℕ}
  {P Q T : Matrix I I Z}

namespace Arrow

def descend (a : Arrow e P Q) : Coker P →ₗ[Z] Coker Q :=
  (image P).liftQ ((image Q).mkQ.comp a.L.mulVecLin) (by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (image Q).mkQ (a.L *ᵥ (P *ᵥ x)) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨a.D *ᵥ x,by
      change Q *ᵥ (a.D *ᵥ x) = _
      rw [mulVec_mulVec,mulVec_mulVec,a.relation]⟩)

omit [DecidableEq I] in
theorem descent (a : Arrow e P Q) (x : I → Z) :
    a.descend ((image P).mkQ x) = (image Q).mkQ (a.L *ᵥ x) := rfl

theorem comp_descend (a : Arrow e P Q) (b : Arrow e Q T) (x : Coker P) :
    (a.comp b).descend x = b.descend (a.descend x) := by
  obtain ⟨v,rfl⟩ := (image P).mkQ_surjective x
  rw [descent,descent,descent,mulVec_mulVec]
  rfl

theorem reverse (a : Arrow e P Q) (x : Coker P) :
    a.back.descend (a.descend x) = x := by
  obtain ⟨v,rfl⟩ := (image P).mkQ_surjective x
  rw [descent,descent,mulVec_mulVec]
  change (image P).mkQ ((a.L.adjugate * a.L) *ᵥ v) = _
  rw [adjugate_mul,a.det_left,one_smul,one_mulVec]

theorem recover (a : Arrow e P Q) (x : Coker Q) :
    a.descend (a.back.descend x) = x := by
  obtain ⟨v,rfl⟩ := (image Q).mkQ_surjective x
  rw [descent,descent,mulVec_mulVec]
  change (image Q).mkQ ((a.L * a.L.adjugate) *ᵥ v) = _
  rw [mul_adjugate,a.det_left,one_smul,one_mulVec]

def iso (a : Arrow e P Q) : Coker P ≃ₗ[Z] Coker Q :=
  LinearEquiv.ofLinearMap a.descend a.back.descend (LinearMap.ext a.recover) (LinearMap.ext a.reverse)

end Arrow

end WilliamsSSE.Paper.PresentationArrow
end
