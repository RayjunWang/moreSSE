import Paper.FormsIntegralSolver

/-! # Finiteness for arbitrary families of modules of fixed abelian rank -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms.IntegralAction
open Module Matrix WilliamsSSE.Lattice WilliamsSSE.Order
open WilliamsSSE.Paper.Forms
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
variable {s n g : ℕ} {o : Basis (Fin s) ℚ E} {h : Integral Λ.toAddSubgroup o}

theorem finite_family [IsSemisimpleRing E] (h : Integral Λ.toAddSubgroup o)
    {α : Type} (M : α → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)]
    (b : ∀ i, Basis (Fin n) ℤ (M i)) (p : ∀ i j, (M i ≃ₗ[Λ] M j) → i=j) :
    Finite α ∧ Nat.card α ≤
      (2*transition n (limit s n (entriesBound (structureTable o))) 2+1)^(n*n*(s+1)) := by
  refine classes (fun i => input h (b i)) (fun i => uniform h (rep Λ (b i))) ?_
  intro i j e
  obtain ⟨f⟩ := (classification h (b i) (b j)).mp e
  exact p i j f.symm

end WilliamsSSE.Paper.Forms.IntegralAction
end
