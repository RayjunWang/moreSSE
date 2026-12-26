import Paper.CyclePadding

/-!
# Exchanging both real slots and both padding slots has determinant one
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cycles
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer Williams.StationaryTriangles
open WilliamsSSE.Bridge WilliamsSSE.Rotation WilliamsSSE.Detection
open Matrix Polynomial Filter WilliamsSSE.Delay Williams.PositiveDelay
variable {N k m d : ℕ} {I : Type} [Fintype I] [DecidableEq I] {e : I ↪ ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
open scoped Fin.NatCast Fin.CommRing

def interchange : Matrix (Fin 2) (Fin 2) Z := !![0,1;1,0]

def twiceSwap : Matrix Four Four Z := fromBlocks interchange 0 0 interchange

theorem interchange_square : interchange * interchange = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [interchange, Matrix.mul_apply,Fin.sum_univ_two]

theorem twice_stable : Elementary.StableWord twiceSwap :=
  Elementary.double interchange_square interchange_square

theorem twice_det : twiceSwap.det = 1 := by
  rw [twiceSwap,det_fromBlocks_zero₂₁,← Matrix.det_mul,interchange_square,det_one]

theorem twice_comm (d : ℕ) :
    twiceSwap * paddedMatrix (Switch.pair d) = paddedMatrix (Switch.pair d) * twiceSwap := by
  have e : interchange * Switch.pair d = Switch.pair d * interchange := by
    ext i j
    rw [Switch.pair,Phase.diagonalList,mul_diagonal,diagonal_mul,mul_comm]
  simp [twiceSwap,paddedMatrix,fromBlocks_multiply,e]

theorem twice_labels (a : M) :
    Marks.cols (paddedNames (Switch.both a)) twiceSwap =
      Switch.flip M ∘ paddedNames (Switch.both a) := by
  funext i
  rw [Marks.cols,padded_eval,Switch.value]
  cases i with
  | inl i => fin_cases i <;> simp [Matrix.col,twiceSwap,interchange,Switch.flip,paddedNames,Switch.both]
  | inr i => simp [Matrix.col,twiceSwap,paddedNames]

end WilliamsSSE.Paper.Cycles
end
