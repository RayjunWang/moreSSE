import Paper.RowDense
import Paper.CentralFive

/-! # The three integer summands for the five-state example -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}

open Central.Model5

theorem five_terms :
    terms forward backward = (0,-3,0) ∧
    terms (ints A) 1 = (0,0,0) ∧
    terms X1 Z1 = (3,-9,12) ∧
    terms (-1 : Rect 5 5) (-ints A) = (0,0,1) := by
  refine ⟨exact_terms ?_ ?_,exact_terms ?_ ?_,exact_terms ?_ ?_,exact_terms ?_ ?_⟩
  all_goals decide +kernel

end WilliamsSSE.Paper.RowTest
end
