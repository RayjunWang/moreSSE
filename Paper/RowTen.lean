import Paper.RowHistory
import Paper.SmallTen
import Paper.OrdinaryZero
import Paper.OrdinaryOne
import Paper.OrdinaryTwo

/-! # The three signed words at order 30 and all their period-three readings -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed hiding record
open Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
open scoped Fin.CommRing Fin.NatCast
open SmallGraphs

def positions (j : Fin 3) (l : List (ℕ × ℤ)) : List ℕ :=
  (l.zipIdx 1).filterMap fun x => if three.digit x.1.2 = j then some x.2 else none

open OrdinaryZero in
theorem trace_zero :
    Trace three (ints A10.2) (ints (A30 0).2)
      (ints ((incidence 9).submatrix (numbering 9) (Equiv.refl _))) log1 := by
  have x : matrix 30 30 input = ints (A30 0).2 := agree (by decide +kernel)
  have y : matrix 10 10 target = ints A10.2 := agree (by decide +kernel)
  have u : matrix 30 10 u1 = ints ((incidence 9).submatrix (numbering 9) (Equiv.refl _)) :=
    agree (by decide +kernel)
  have w := record
  rw [x,y,u] at w
  exact w

open OrdinaryOne in
theorem trace_one :
    Trace three (ints A10.2) (ints (A30 1).2)
      (ints ((incidence 9).submatrix (numbering 9) (Equiv.refl _))) log1 := by
  have x : matrix 30 30 input = ints (A30 1).2 := agree (by decide +kernel)
  have y : matrix 10 10 target = ints A10.2 := agree (by decide +kernel)
  have u : matrix 30 10 u1 = ints ((incidence 9).submatrix (numbering 9) (Equiv.refl _)) :=
    agree (by decide +kernel)
  have w := record
  rw [x,y,u] at w
  exact w

open OrdinaryTwo in
theorem trace_two :
    Trace three (ints A10.2) (ints (A30 2).2)
      (ints ((incidence 9).submatrix (numbering 9) (Equiv.refl _))) log1 := by
  have x : matrix 30 30 input = ints (A30 2).2 := agree (by decide +kernel)
  have y : matrix 10 10 target = ints A10.2 := agree (by decide +kernel)
  have u : matrix 30 10 u1 = ints ((incidence 9).submatrix (numbering 9) (Equiv.refl _)) :=
    agree (by decide +kernel)
  have w := record
  rw [x,y,u] at w
  exact w

def Table (i : Fin 3) (len : ℕ) (ones twos : List ℕ) : Prop :=
  ∃ log : List (ℕ × ℤ), History three (ints (A30 i).2) (ints A10.2) 0 1 (ints (A30 i).2)
      (ints ((incidence 9).submatrix (numbering 9) (Equiv.refl _))) log ∧
    log.length = len ∧ positions 1 log = ones ∧ positions 2 log = twos ∧
    ∃ z, Chain (SG.rule 3) (ints (A30 i).2) (ints A10.2)
      (ints ((incidence 9).submatrix (numbering 9) (Equiv.refl _))) z ∧ atLevel 2 z = i

theorem Trace.table {i : Fin 3} {log : List (ℕ × ℤ)} {ones twos : List ℕ}
    (w : Trace three (ints A10.2) (ints (A30 i).2)
      (ints ((incidence 9).submatrix (numbering 9) (Equiv.refl _))) log)
    (a : log.length = n) (b : positions 1 log = ones) (c : positions 2 log = twos)
    (d : total three log = i) : Table i n ones twos := by
  obtain ⟨z,h,t⟩ := w.chain
  exact ⟨log,w.history,a,b,c,z,h,t.trans d⟩

theorem ten_table :
    Table 0 11 [] [] ∧ Table 1 21 [6,9] [2,5,7,8] ∧ Table 2 21 [6,11] [2,3,4] := by
  refine ⟨trace_zero.table ?_ ?_ ?_ ?_,trace_one.table ?_ ?_ ?_ ?_,trace_two.table ?_ ?_ ?_ ?_⟩
  all_goals decide +kernel

end WilliamsSSE.Paper.RowTest
end
