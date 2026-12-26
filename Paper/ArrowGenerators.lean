import Paper.ArrowCokernel

/-!
# Equality of cokernel maps and the column criterion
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

theorem generator (a : Arrow e P Q) (i : I) :
    a.iso (generators P i) = (image Q).mkQ (a.L.col i) := by
  change a.descend ((image P).mkQ (Pi.single i 1)) = _
  rw [descent,mulVec_single_one]

theorem columns (a b : Arrow e P Q) (s : a.iso = b.iso) :
    ∀ j, ∃ y, (b.L - a.L).col j = Q *ᵥ y := by
  intro j
  have t := congrArg (fun g : Coker P ≃ₗ[Z] Coker Q => g (generators P j)) s.symm
  rw [b.generator,a.generator] at t
  have h : (image Q).mkQ (b.L.col j - a.L.col j) = 0 := by rw [map_sub,t,sub_self]
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨y,w⟩ := h
  exact ⟨y,w.symm⟩

theorem equal_on_generators (a b : Arrow e P Q)
    (s : ∀ j, a.iso (generators P j) = b.iso (generators P j)) : a.iso = b.iso := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨v,rfl⟩ := (canonical P).spans x
  change a.iso (∑ j, v j • generators P j) = b.iso (∑ j, v j • generators P j)
  simp only [map_sum,map_smul,s]

theorem iff_columns (a b : Arrow e P Q) :
    a.iso = b.iso ↔ ∀ j, ∃ y, (b.L - a.L).col j = Q *ᵥ y := by
  refine ⟨a.columns b,fun h => a.equal_on_generators b (fun j => ?_)⟩
  rw [generator,generator]
  symm
  apply sub_eq_zero.mp
  rw [← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  obtain ⟨v,hv⟩ := h j
  exact ⟨v,hv.symm⟩

end Arrow

end WilliamsSSE.Paper.PresentationArrow
end
