import Paper.FormsIntertwine

/-! # Isomorphism testing, explicit inverses and automorphism generators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms.IntegralAction
open Module Matrix WilliamsSSE.Lattice WilliamsSSE.Order
open WilliamsSSE.Paper.Forms
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
variable {s n g : ℕ} {o : Basis (Fin s) ℚ E} {h : Integral Λ.toAddSubgroup o}
variable {M P : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup P] [Module Λ P]
variable {b : Basis (Fin n) ℤ M} {d : Basis (Fin n) ℤ P} {A U : Square n}

variable [IsSemisimpleRing E]

theorem decide (h : Integral Λ.toAddSubgroup o) (b : Basis (Fin n) ℤ M)
    (d : Basis (Fin n) ℤ P) :
    (∃ x, findIso (entriesBound (structureTable o)) (input h b) (input h d) = some x) ↔
      Nonempty (P ≃ₗ[Λ] M) :=
  (isomorphism (uniform h (rep Λ b))).trans (classification h b d)

omit [IsSemisimpleRing E] in
theorem returns (t : findIso g (input h b) (input h d) = some (A,U)) :
    ∃ e : P ≃ₗ[Λ] M, written b d e = A ∧ written d b e.symm = U :=
  (pairs h b d A U).mp (witness t)

theorem generators (h : Integral Λ.toAddSubgroup o) (b : Basis (Fin n) ℤ M) (A : Square n) :
    A ∈ Submonoid.closure {B | B ∈ generateAut (entriesBound (structureTable o)) (input h b)} ↔
      ∃ e : M ≃ₗ[Λ] M, written b b e = A := by
  refine (automorphisms (A:=A) (uniform h (rep Λ b))).trans ?_
  constructor
  · rintro ⟨U,p⟩
    exact ⟨toEquiv p,(read_back p).1⟩
  rintro ⟨e,rfl⟩
  exact ⟨_,ofEquiv h b b e⟩

end WilliamsSSE.Paper.Forms.IntegralAction
end
