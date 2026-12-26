import Paper.TriangularImage

/-! # Passing from triangular generation to the ordered automorphism quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Signed
variable {N j m : ℕ} {A : Mat m m}

theorem all_values (s : ∀ v, hit A N v) : Function.Surjective (character A N) := by
  intro v
  obtain ⟨w,e⟩ := QuotientAddGroup.mk_surjective v.toAdd
  obtain ⟨y,h⟩ := s w
  exact ⟨y,congrArg Multiplicative.ofAdd (h.trans e)⟩

theorem full_image (h : PrimitiveGraph A) (l : SG.Tail A N)
    (e : SG.group A N = ⊥) (s : ∀ v, hit A N v) :
    ∃ H : Subgroup (automorphisms A), ∃ _ : H.Normal,
      (∀ x, x ∈ H ↔ WordAction x.val) ∧
      Nonempty ((automorphisms A ⧸ H) ≃* Multiplicative (SG.Vector N)) := by
  let F := (character A N).comp (realizeEquiv A).symm.toMonoidHom
  have onto : Function.Surjective F := (all_values s).comp (realizeEquiv A).symm.surjective
  let q := QuotientGroup.quotientKerEquivOfSurjective F onto
  refine ⟨F.ker,inferInstance,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := (realizeEquiv A).surjective x
    change (realizeEquiv A).symm ((realizeEquiv A) y) ∈ (character A N).ker ↔
      WordAction (equiv y)
    rw [MulEquiv.symm_apply_apply,ker_iff h l,action_realized]
  · have t : Nonempty (Values A N ≃+ SG.Vector N) := by
      unfold Values
      rw [e]
      exact ⟨QuotientAddGroup.quotientBot⟩
    obtain ⟨t⟩ := t
    exact ⟨q.trans t.toMultiplicative⟩

end WilliamsSSE.Paper.Stationary
end
