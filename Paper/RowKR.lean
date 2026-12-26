import Paper.RowPath

/-! # A sparse implementation of the three terms at period two -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {R S : Rows} {r s : Row}

def first (m : ℕ) (R S : Rows) :=
  scan m fun i => scan m fun j =>
    if i < j then along R S i i (fun k => along R S j j fun l => if l < k then 1 else 0)
    else 0

def second (m : ℕ) (R S : Rows) :=
  scan m fun i => scan m fun j =>
    if i < j then along R S i j (fun k => along R S j i fun l => if l ≤ k then 1 else 0)
    else 0

def bin (r : ℤ) := r*(r-1)/2

def third (m : ℕ) (R S : Rows) :=
  scan m fun i => tally (atRow R i) fun k r => bin r * (coeff (atRow S k) i)^2

theorem first_eq (h : within n R = true) (S : Rows) (m : ℕ) :
    first m R S = krA (matrix m n R) (matrix n m S) := by
  simp only [first,scan_sum,krA]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  by_cases d : i < j
  · rw [if_pos (show i.val < j.val from d),along_sum h _ i i]
    apply sum_congr rfl;intro k _
    rw [along_sum h _ j j,mul_sum]
    apply sum_congr rfl;intro l _
    by_cases e : l < k
    · rw [if_pos (show l.val < k.val from e),termA,yes_of ⟨d,e⟩,face,face]
      ring
    rw [if_neg (show ¬l.val < k.val from e),termA,yes_not (fun t => e t.2)]
    ring
  rw [if_neg (show ¬i.val < j.val from d)]
  simp [termA,d,yes]

theorem second_eq (h : within n R = true) (S : Rows) (m : ℕ) :
    second m R S = krB (matrix m n R) (matrix n m S) := by
  simp only [second,scan_sum,krB]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  by_cases d : i < j
  · rw [if_pos (show i.val < j.val from d),along_sum h _ i j]
    apply sum_congr rfl;intro k _
    rw [along_sum h _ j i,mul_sum]
    apply sum_congr rfl;intro l _
    by_cases e : l ≤ k
    · rw [if_pos (show l.val ≤ k.val from e),termB,yes_of ⟨d,e⟩,face,face]
      ring
    rw [if_neg (show ¬l.val ≤ k.val from e),termB,yes_not (fun t => e t.2)]
    ring
  rw [if_neg (show ¬i.val < j.val from d)]
  simp [termB,d,yes]

theorem third_eq (h : within n R = true) (u : proper R = true) (S : Rows) (m : ℕ) :
    third m R S = krC (matrix m n R) (matrix n m S) := by
  rw [third,scan_sum,krC]
  apply sum_congr rfl;intro i _
  rw [tally_matrix h u i _ (by simp [bin])]
  rfl

end WilliamsSSE.Paper.RowTest
end
