import Paper.RowJoin

/-! # Correctness of the integer rectangle multiplication test -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {R S : Rows} {r s : Row}

def times (R S : Rows) : Rows := R.map (applyRows S)

theorem times_at (R S : Rows) (i : ℕ) : atRow (times R S) i = applyRows S (atRow R i) := by
  simp only [times,atRow,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases R[i]? <;> rfl

theorem times_valid (u : within n R = true) :
    matrix m k (times R S) = matrix m n R * matrix n k S := by
  ext i j
  rw [Matrix.mul_apply]
  change coeff (atRow (times R S) i) j = _
  rw [times_at,apply_coeff,act_matrix u i]
  rfl

theorem product_eq (u : within n R = true) {T : Rows} (w : times R S = T) :
    matrix m k T = matrix m n R * matrix n k S := by
  rw [← w,times_valid u]

end WilliamsSSE.Paper.RowTest
end
