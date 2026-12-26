import Paper.ListsResidues

/-! # The bound on D/bD without a finite generation assumption -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ReductionLists
open Williams Williams.Marks Finset
variable {I M N : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M] [AddCommGroup N]
  {S : Finset I} {v w : I → M} {a b : ℕ}


theorem killed_image [Module.IsTorsionFree ℤ M] (h : Module.rank ℤ M ≤ a)
    (hb : 0 < b) (π : M →+ N) (sur : Function.Surjective π)
    (kill : ∀ y : N, b • y = 0) : Finite N ∧ Nat.card N ≤ b^a := by
  have fin : Finite N := by
    by_contra h'
    have := not_finite_iff_infinite.mp h'
    let f : Fin (b^a+1) → N := fun i => Infinite.natEmbedding N i.val
    have e := injective_bound h hb π sur kill f
      ((Infinite.natEmbedding N).injective.comp Fin.val_injective)
    rw [Fintype.card_fin] at e
    omega
  let := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card]
  exact ⟨fin,injective_bound h hb π sur kill id Function.injective_id⟩

abbrev multiples (M : Type*) [AddCommGroup M] (b : ℕ) : AddSubgroup M :=
  (nsmulAddMonoidHom b : M →+ M).range

/-- The final assertion of Lemma 7.1, also for a non-free group of finite rank. -/
theorem quotient [Module.IsTorsionFree ℤ M] (h : Module.rank ℤ M ≤ a)
    (hb : 0 < b) :
    Finite (M ⧸ multiples M b) ∧ Nat.card (M ⧸ multiples M b) ≤ b^a := by
  have f := QuotientAddGroup.mk'_surjective (multiples M b)
  apply killed_image h hb _ f
  intro y
  obtain ⟨x,rfl⟩ := f y
  rw [← map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff (N := multiples M b) (b • x)).mpr ⟨x,rfl⟩

end WilliamsSSE.Paper.ReductionLists
end
