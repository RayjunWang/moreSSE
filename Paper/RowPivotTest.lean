import Paper.RowPivots

/-! # Finite entry tests for the pivot and rank certificates -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {P : Rect m n} {Q : Rect n k}

def matchEntries {m n : ℕ} (A B : Rect m n) : Bool :=
  (List.finRange m).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)
theorem agree {m n : ℕ} {A B : Rect m n} (h : matchEntries A B = true) : A = B := by
  apply Matrix.ext
  simpa only [matchEntries,List.all_eq_true,List.mem_finRange,true_implies,
    decide_eq_true_eq] using h

def pivotTest (m n : ℕ) (R : Rows) (xs : List ℕ) : Bool :=
  (List.finRange n).all fun i =>
    let a := xs.getD i.val m
    decide (a < m) &&
    ((List.finRange n).all fun j =>
      decide (i < j → a < xs.getD j.val m) &&
      decide (coeff (atRow R a) j.val = if i=j then 1 else 0)) &&
    ((List.finRange m).all fun j => decide (j.val < a → coeff (atRow R j.val) i.val = 0))

theorem pivots {R : Rows} {xs : List ℕ} (h : pivotTest m n R xs = true) :
    Echelon (matrix m n R) := by
  simp only [pivotTest,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fun i => ⟨_,(h i).1.1⟩,fun i j l => ((h i).1.2 j).1 l,
    fun i j => ((h i).1.2 j).2,fun i j => (h j).2 i⟩

theorem regular {R S : Rows} (xs : List ℕ) (d : ℤ) (V : Rows)
    (a : within m S = true) (e : pivotTest m n R xs = true) (b : 0 < d)
    (c : matchEntries (matrix n n (times S V)) (d • (1 : Rect n n)) = true) :
    Regular (matrix m n R) (matrix n m S) :=
  ⟨pivots e, d, b, matrix m n V, (times_valid a).symm.trans (agree c)⟩

end WilliamsSSE.Paper.RowTest
end
