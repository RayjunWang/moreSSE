import Paper.DetMemo
import Paper.DetReverse

/-! # Division-free determinants from truncated principal characteristic series -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegralDet
open Matrix Finset PowerSeries
variable {m n k j l t d N : ℕ}

def before (i : Fin (N+1)) (j : ℕ) : Fin (N+1) := ⟨i.val-j,by omega⟩
def restrictTo (i : Fin (N+1)) (j : ℕ) : Fin (N+1) := ⟨min j i.val,by omega⟩

def convolve (u v : Fin (N+1) → ℤ) : Fin (N+1) → ℤ :=
  keep fun i => ∑ j ∈ range (i.val+1), u (restrictTo i j) * v (before i j)

def buffers (N : ℕ) : (n : ℕ) → Mat n n → Vector ℤ (N+1)
  | 0,_ => Vector.ofFn (fun i => if i.val = 0 then 1 else 0)
  | n+1,A =>
    let v := buffers N n (sectionMat A)
    let u := Vector.ofFn (fun i : Fin (N+1) => item A i.val)
    Vector.ofFn fun i => ∑ j ∈ range (i.val+1), view u (restrictTo i j) * view v (before i j)

def coefficients (N n : ℕ) (A : Mat n n) := view (buffers N n A)

theorem coefficients_zero (A : Mat 0 0) :
    coefficients N 0 A = fun i => if i.val = 0 then 1 else 0 := by
  rw [coefficients,buffers,view_ofFn]

theorem coefficients_succ (A : Mat (n+1) (n+1)) :
    coefficients N (n+1) A = convolve (keep (fun i => item A i.val))
      (coefficients N n (sectionMat A)) := by
  simp only [coefficients,buffers,view_ofFn,convolve,keep_eq]

theorem coefficients_eq (A : Mat n n) (i : Fin (N+1)) :
    coefficients N n A i = coeff i.val (form A).det := by
  induction n generalizing i with
  | zero => rw [coefficients_zero,Matrix.det_fin_zero,coeff_one]
  | succ n ih =>
    rw [coefficients_succ,next_det,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [convolve,keep_eq]
    apply sum_congr rfl
    intro j hj
    rw [item_eq,ih]
    simp [restrictTo,before,min_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]

def determinant (A : Mat n n) := (-1:ℤ)^n * coefficients n n A (Fin.last n)

theorem determinant_eq (A : Mat n n) : determinant A = A.det := by
  rw [determinant,coefficients_eq,Fin.val_last,recover]

end WilliamsSSE.Paper.IntegralDet
