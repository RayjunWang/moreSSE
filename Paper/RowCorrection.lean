import Paper.RowMotion

/-! # Sparse evaluation of the constant-vertex terms -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {R S : Rows} {r s : Row}

def tail (R S : Rows) (i j : ℕ) :=
  along R S i i fun u => if j < u then 1 else 0

theorem tail_row (x : within n R = true) (S : Rows) (i : Fin m) (k : Fin n) :
    tail R S i k = rowTail (matrix m n R) (matrix n m S) i k := by
  rw [tail,along_sum x _ i i,rowTail,above]
  apply sum_congr rfl;intro l _
  by_cases h : k < l
  · rw [if_pos (show k.val < l.val from h),yes_of h,mul_one,one_mul]
  rw [if_neg (show ¬k.val < l.val from h),yes_not h,mul_zero,zero_mul]

theorem tail_col (y : within m S = true) (R : Rows) (i : Fin m) (k : Fin n) :
    tail S R k i = colTail (matrix m n R) (matrix n m S) i k := by
  rw [tail,along_sum y _ k k,colTail,above]
  apply sum_congr rfl;intro l _
  by_cases h : i < l
  · rw [if_pos (show i.val < l.val from h),yes_of h,mul_one,one_mul]
    exact mul_comm _ _
  rw [if_neg (show ¬i.val < l.val from h),yes_not h,mul_zero,zero_mul]

def extra (R S : Rows) (i k : ℕ) (r : ℤ) :=
  let s := coeff (atRow S k) i
  if s=0 then 0 else
    let z := r*s
    let c := tail S R k i
    let d := tail R S i k
    z*c^2 + bin (z+1)*c + bin z*d + s*((r^3-r)/3)

theorem extra_zero (R S : Rows) (i k : ℕ) : extra R S i k 0 = 0 := by
  simp [extra,bin]

theorem extra_eq (x : within n R = true) (y : within m S = true) (i : Fin m) (k : Fin n) :
    extra R S i k (matrix m n R i k) =
      restPart (matrix m n R) (matrix n m S) i k := by
  unfold extra
  simp only [tail_col y _ i k,tail_row x _ i k]
  split
  · next h =>
    change matrix n m S k i=0 at h
    simp [restPart,rowPart,colPart,fixedTerm,mass,face,h,Second.chooseTwo]
  rfl

def lower (m : ℕ) (R S : Rows) :=
  scan m fun i => tally (atRow R i) (extra R S i)

def periodThree (m : ℕ) (R S : Rows) := triangle m R S + lower m R S

theorem periodThree_eq (x : within n R = true) (y : within m S = true) (z : proper R = true) :
    periodThree m R S = threeSum (matrix m n R) (matrix n m S) := by
  rw [periodThree,threeSum,triangle_sum x y,lower,scan_sum]
  apply congrArg₂ (·+·) rfl
  apply sum_congr rfl;intro i _
  rw [tally_matrix x z i _ (extra_zero R S i)]
  exact sum_congr rfl fun k _ => extra_eq x y i k

end WilliamsSSE.Paper.RowTest
end
