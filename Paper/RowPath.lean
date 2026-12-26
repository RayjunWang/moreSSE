import Paper.RowProduct

/-! # Evaluating selected walks in two sparse half-edge tables -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {R S : Rows} {r s : Row}

def walk (R S : Rows) (i : ℕ) (f : ℕ → ℕ → ℤ) :=
  act (atRow R i) (fun k => act (atRow S k) (f k))

def along (R S : Rows) (i j : ℕ) (f : ℕ → ℤ) :=
  act (atRow R i) fun k =>
    let s := coeff (atRow S k) j
    if s=0 then 0 else s*f k

theorem walk_sum (x : within n R = true) (y : within m S = true)
    (i : Fin m) (f : ℕ → ℕ → ℤ) :
    walk R S i f = ∑ j : Fin m, ∑ k : Fin n,
      face (matrix m n R) (matrix n m S) i j k * f k j := by
  rw [walk,act_matrix x i,sum_comm]
  apply sum_congr rfl;intro k _
  rw [act_matrix y k,mul_sum]
  exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

theorem along_sum (x : within n R = true) (S : Rows)
    (i j : Fin m) (f : ℕ → ℤ) :
    along R S i j f = ∑ k : Fin n,
      face (matrix m n R) (matrix n m S) i j k * f k := by
  rw [along,act_matrix x i]
  apply sum_congr rfl;intro k _
  change matrix m n R i k * (if matrix n m S k j=0 then 0 else matrix n m S k j*f k) =
    matrix m n R i k * matrix n m S k j * f k
  split <;> simp_all [mul_assoc]

end WilliamsSSE.Paper.RowTest
end
