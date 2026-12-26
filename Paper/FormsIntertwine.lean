import Paper.FormsEquivariant

/-! # Module equivalences are exactly the pairs of matrix arrows -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms.IntegralAction
open Module Matrix WilliamsSSE.Lattice WilliamsSSE.Order
open WilliamsSSE.Paper.Forms
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
variable {s n g : ℕ} {o : Basis (Fin s) ℚ E} {h : Integral Λ.toAddSubgroup o}
variable {M P : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup P] [Module Λ P]
variable {b : Basis (Fin n) ℤ M} {d : Basis (Fin n) ℤ P} {A U : Square n}

def written (b : Basis (Fin n) ℤ M) (d : Basis (Fin n) ℤ P)
    (e : P ≃ₗ[Λ] M) : Square n :=
  LinearMap.toMatrix d b (e.toLinearMap.restrictScalars ℤ)

theorem read_back (p : Arrow (input h b) (input h d) A U) :
    written b d (toEquiv p) = A ∧ written d b (toEquiv p).symm = U :=
  ⟨LinearMap.toMatrix_toLin d b A,LinearMap.toMatrix_toLin b d U⟩

omit [Algebra ℚ E] in
theorem written_inverse (b : Basis (Fin n) ℤ M) (d : Basis (Fin n) ℤ P) (e : P ≃ₗ[Λ] M) :
    written b d e * written d b e.symm = 1 := by
  rw [written,written,← LinearMap.toMatrix_comp,← LinearMap.toMatrix_id b]
  apply congrArg
  exact LinearMap.ext (fun x => e.apply_symm_apply x)

omit [Algebra ℚ E] in
theorem written_law (b : Basis (Fin n) ℤ M) (d : Basis (Fin n) ℤ P)
    (e : P ≃ₗ[Λ] M) (x : Λ) :
    rep Λ b x * written b d e = written b d e * rep Λ d x := by
  rw [rep_eq,rep_eq,written,← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
  apply congrArg
  exact LinearMap.ext fun y => (e.map_smul x y).symm

theorem ofEquiv (h : Integral Λ.toAddSubgroup o) (b : Basis (Fin n) ℤ M)
    (d : Basis (Fin n) ℤ P) (e : P ≃ₗ[Λ] M) :
    Arrow (input h b) (input h d) (written b d e) (written d b e.symm) := by
  refine ⟨written_inverse b d e,written_inverse d b e.symm,?_⟩
  rintro (_|i)
  · simp only [input,data,one_mul,mul_one]
  exact written_law b d e (member h i)

theorem pairs (h : Integral Λ.toAddSubgroup o) (b : Basis (Fin n) ℤ M)
    (d : Basis (Fin n) ℤ P) (A U : Square n) :
    Arrow (input h b) (input h d) A U ↔
      ∃ e : P ≃ₗ[Λ] M, written b d e = A ∧ written d b e.symm = U := by
  refine ⟨fun p => ⟨toEquiv p,read_back p⟩,?_⟩
  rintro ⟨e,rfl,rfl⟩
  exact ofEquiv h b d e

theorem classification (h : Integral Λ.toAddSubgroup o) (b : Basis (Fin n) ℤ M)
    (d : Basis (Fin n) ℤ P) :
    Isomorphic (input h b) (input h d) ↔ Nonempty (P ≃ₗ[Λ] M) := by
  constructor
  · rintro ⟨A,U,p⟩
    exact ⟨toEquiv p⟩
  rintro ⟨e⟩
  exact ⟨_,_,ofEquiv h b d e⟩

end WilliamsSSE.Paper.Forms.IntegralAction
end
