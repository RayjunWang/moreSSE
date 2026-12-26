import Paper.TimeDetReserve

/-! # Lift the projected basis and recover the full integer image -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Finset
namespace ColumnBasis
variable {r m l k t j D : ℕ}
open Williams.PositiveDelay
open Pivot (select Panel)
variable {n₀ : ℕ} {A : Pivot.Z m n₀} {B : Pivot.Z r n₀} {H : Pivot.Z r r}

def basis (A : Pivot.Z m n₀) := divideBy (liftRows A * projectedBase A) (divisor A)

theorem basis_lift (A : Pivot.Z m n₀) :
    ∃ U, project A * U = projectedBase A ∧ A * U = basis A := by
  have t : ∀ i, (projectedBase A).col i ∈ lattice (project A) := by
    rw [← (base_project A).2];exact has_col _
  obtain ⟨U,e⟩ := (Minors.columns _ _).mp t
  refine ⟨U,e,?_⟩
  rw [basis,← e,← Matrix.mul_assoc,lift_project,Matrix.smul_mul]
  ext i j
  simp [divideBy,divisor_ne]

theorem basis_restrict (A : Pivot.Z m n₀) :
    (basis A).submatrix (select A).rows id = projectedBase A := by
  obtain ⟨U,e,u⟩ := basis_lift A
  rw [← u,← e]
  rfl

theorem basis_independent (A : Pivot.Z m n₀) :
    Function.Injective (basis A).mulVec := by
  intro x y e
  apply Matrix.mulVec_injective_of_det_ne_zero (M:=projectedBase A) (base_project A).1
  rw [← basis_restrict]
  funext i
  exact congrFun e ((select A).rows i)

theorem basis_span (A : Pivot.Z m n₀) : lattice (basis A) = lattice A := by
  obtain ⟨U,e,u⟩ := basis_lift A
  have t : ∀ i, (project A).col i ∈ lattice (projectedBase A) := by
    rw [(base_project A).2];exact has_col _
  obtain ⟨V,w⟩ := (Minors.columns _ _).mp t
  have z : basis A * V = A := by
    have a : divisor A • (basis A * V) = divisor A • A := by
      rw [← u,← Matrix.smul_mul,← Matrix.smul_mul,← lift_project,
        Matrix.mul_assoc (liftRows A) (project A) U,e,Matrix.mul_assoc,w]
    ext i j
    exact mul_left_cancel₀ (divisor_ne A) (congrFun (congrFun a i) j)
  apply le_antisymm
  · rw [← u]
    exact fun _ h => Minors.grows U h
  exact le_of_cols ((Minors.columns _ _).mpr ⟨V,z⟩)

theorem basis_correct (A : Pivot.Z m n₀) : ImageBasis.Base A (basis A) := by
  refine ⟨basis_independent A,fun y => ?_⟩
  change y ∈ lattice A ↔ y ∈ lattice (basis A)
  rw [basis_span]

end ColumnBasis

end WilliamsSSE.Paper.Fast
end
