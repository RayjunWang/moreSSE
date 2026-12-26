import Paper.TimeRows

/-! # A nonsingular column minor supplies all the required scalar columns -/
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

theorem det_reserve (e : lattice H ≤ lattice B) :
    Reserve H.det.natAbs 0 B := by
  intro i _
  apply e
  have p : Pi.single i H.det ∈ lattice H := by
    refine ⟨H.adjugate.col i,?_⟩
    change (H*H.adjugate).col i = _
    rw [mul_adjugate]
    funext j
    simp [Matrix.col,Pi.single_apply,Matrix.intCast_apply]
  by_cases t : 0≤H.det
  · rwa [Int.natAbs_of_nonneg t]
  rw [show (H.det.natAbs:ℤ) = -H.det by omega]
  have w : (Pi.single i (-H.det) : Fin r → ℤ) = -Pi.single i H.det := by
    funext j
    by_cases u : j=i <;> simp [u]
  rw [w]
  exact (lattice H).neg_mem p

def project (A : Pivot.Z m n₀) := A.submatrix (select A).rows id
def liftRows (A : Pivot.Z m n₀) :=
  A.submatrix id (select A).cols * ((select A).block A).adjugate
def divisor (A : Pivot.Z m n₀) := ((select A).block A).det

theorem lift_project (A : Pivot.Z m n₀) :
    liftRows A * project A = divisor A • A := by
  have e := Pivot.local_inverse (Pivot.selected A).1 (Pivot.selected A).2
  rw [Pivot.embed_mul] at e
  exact e

theorem divisor_ne (A : Pivot.Z m n₀) : divisor A ≠ 0 := (Pivot.selected _).1

theorem reserve_project (A : Pivot.Z m n₀) :
    Reserve (divisor A).natAbs 0 (project A) := by
  apply det_reserve (H:=(select A).block A)
  apply le_of_cols
  exact fun i => has_col (project A) ((select A).cols i)

def projectedBase (A : Pivot.Z m n₀) := triangular (divisor A).natAbs (project A)

theorem base_project (A : Pivot.Z m n₀) :
    (projectedBase A).det ≠ 0 ∧ lattice (projectedBase A)=lattice (project A) :=
  triangular_correct (Int.natAbs_pos.mpr (divisor_ne _)) (reserve_project _)

end ColumnBasis

end WilliamsSSE.Paper.Fast
end
