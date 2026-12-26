import Paper.FormsExtend

/-! # The coordinate lattice and the action of integral matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms.IntegralAction
open Module Matrix WilliamsSSE.Lattice WilliamsSSE.Order
open WilliamsSSE.Paper.Forms
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
variable {s n g : ℕ} {o : Basis (Fin s) ℚ E} {h : Integral Λ.toAddSubgroup o}

def grid (n : ℕ) : AddSubgroup (Fin n → ℚ) where
  carrier := {v | ∀ i, ∃ z : ℤ, v i = z}
  add_mem' := by
    intro x y a b i
    obtain ⟨r,t⟩ := a i
    obtain ⟨s,u⟩ := b i
    exact ⟨r+s,by rw [Pi.add_apply,t,u,Int.cast_add]⟩
  zero_mem' := fun _ => ⟨0,by simp⟩
  neg_mem' := by
    intro x a i
    obtain ⟨r,t⟩ := a i
    exact ⟨-r,by rw [Pi.neg_apply,t,Int.cast_neg]⟩

abbrev standard (n : ℕ) := Pi.basisFun ℚ (Fin n)

theorem integral (n : ℕ) : Integral (grid n) (standard n) := by
  constructor
  · intro i j
    by_cases e : j=i
    · exact ⟨1,by simp [standard,e]⟩
    exact ⟨0,by simp [standard,Pi.basisFun_apply,Pi.single_eq_of_ne e]⟩
  intro x a i
  simpa [standard] using a i

theorem preserves (A : Square n) :
    Keeps (grid n) (Matrix.toLinAlgEquiv' (rational n A)) := by
  intro x p i
  choose u e using (show ∀ j, ∃ z : ℤ, x j = z from p)
  refine ⟨∑ j, A i j * u j,?_⟩
  simp only [Matrix.toLinAlgEquiv'_apply,Matrix.mulVec,dotProduct,rational_apply,e,
    Int.cast_sum,Int.cast_mul]

theorem table_standard (A : Square n) :
    table (standard n) (standard n) (Matrix.toLinAlgEquiv' (rational n A)) = A := by
  apply faithful
  rw [represents (integral _) (integral _) (preserves A),standard,LinearMap.toMatrix_eq_toMatrix']
  exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

end WilliamsSSE.Paper.Forms.IntegralAction
end
