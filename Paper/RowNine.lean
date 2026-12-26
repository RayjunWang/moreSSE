import Paper.RowHistory
import Paper.SmallNine
import Paper.Ordinary27

/-! # The full signed word and its three odd steps at order 27 -/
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

def oddEntries (n : ℕ) (l : List (ℕ × Triple)) : List (ℕ × ℕ × Triple) :=
  (l.zip ((l.map Prod.fst).drop 1 ++ [n])).filterMap fun x =>
    if two.digit x.1.2 = 1 then some (x.1.1,x.2,x.1.2) else none

open Ordinary27

theorem nine_trace :
    Trace two (ints A9.2) (ints A27.2)
      (ints ((incidence 8).submatrix (numbering 8) (Equiv.refl _))) log1 := by
  have x : matrix 27 27 input = ints A27.2 := agree (by decide +kernel)
  have y : matrix 9 9 target = ints A9.2 := agree (by decide +kernel)
  have u : matrix 27 9 u1 = ints ((incidence 8).submatrix (numbering 8) (Equiv.refl _)) :=
    agree (by decide +kernel)
  have w := record
  rw [x,y,u] at w
  exact w

theorem nine_table :
    (History two (ints A27.2) (ints A9.2) 0 1 (ints A27.2)
      (ints ((incidence 8).submatrix (numbering 8) (Equiv.refl _))) log1) ∧
    log1.length = 18 ∧
    log1.map Prod.fst = [27,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9] ∧
    oddEntries 9 log1 =
      [(27,25,35520,-71040,144817),(22,21,76032,-55151,17424),(18,17,0,-82369,0)] ∧
    ∃ z, Chain (SG.rule 2) (ints A27.2) (ints A9.2)
      (ints ((incidence 8).submatrix (numbering 8) (Equiv.refl _))) z ∧ atLevel 1 z = 1 := by
  obtain ⟨z,h,a⟩ := nine_trace.chain
  exact ⟨nine_trace.history,by decide +kernel,by decide +kernel,by decide +kernel,
    z,h,a.trans (by decide +kernel)⟩

end WilliamsSSE.Paper.RowTest
end
