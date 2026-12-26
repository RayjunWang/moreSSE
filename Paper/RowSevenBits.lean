import Paper.RowDense
import Paper.CentralSeven

/-! # The three separate parities in the seven-state example -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}

open Central.Model7

theorem seven_bits :
    parity (terms X0 Z0) = (0,0,0) ∧
    parity (terms X1 Z1) = (0,1,1) ∧
    parity (terms X2 Z2) = (1,0,1) ∧
    parity (terms X3 Z3) = (0,1,1) ∧
    parity (terms X4 Z4) = (0,0,0) ∧
    parity (terms forward backward) = (1,1,1) := by
  refine ⟨exact_bits ?_ ?_,exact_bits ?_ ?_,exact_bits ?_ ?_,
    exact_bits ?_ ?_,exact_bits ?_ ?_,exact_bits ?_ ?_⟩
  all_goals decide +kernel

end WilliamsSSE.Paper.RowTest
end
