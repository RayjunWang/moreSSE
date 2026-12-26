import Paper.LowRow

/-! # The period-three tail formula for nonnegative rectangles -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}
open Williams.StationaryTriangles
variable {R R' : Rect m n} {S S' : Rect n m}
variable {i j u : Fin m} {k l t : Fin n}

def restPart (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) :=
  rowPart R S i k + colPart R S i k + fixedTerm R S i k

def threeSum (R : Rect m n) (S : Rect n m) :=
  (∑ i, ∑ j, ∑ u, ∑ k, firstPart R S i j u k) +
  ∑ i, ∑ k, restPart R S i k

theorem row_total (R : Rect m n) (S : Rect n m) (i : Fin m) :
    (∑ j, ∑ u, ∑ k, rowTerm R S i j u k) = ∑ k, rowPart R S i k := by
  rw [outer_last]
  exact sum_congr rfl fun k _ => row_sum R S i k

theorem block_total (R : Rect m n) (S : Rect n m) :
    (∑ i, ∑ j, ∑ u, ∑ k, ∑ l, ∑ t, block R S i j u k l t) =
      threeSum R S := by
  simp only [block,threeSum,restPart,sum_add_distrib,free_sum,sum_flat,← mul_sum,
    row_total,col_sum]
  ring

theorem three_natural (P : Mat m n) (Q : Mat n m) :
    atLevel 2 ((SG.rule 3).cost (ints P) (ints Q)) = (threeSum (ints P) (ints Q) : Fin 3) := by
  rw [third_sum,← block_total]
  simp only [Int.cast_sum,block_count]

end WilliamsSSE.Paper.LowPeriods
end
