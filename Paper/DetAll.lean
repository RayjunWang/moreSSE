import Paper.DetAlgorithm

/-! # Division-free determinant evaluation on arbitrary finite indices -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegralDet
open Matrix Finset PowerSeries
variable {m n k j l t d N : ℕ}
variable {I J : Type} [Fintype I] [DecidableEq I]

def eval (A : Matrix I I ℤ) : ℤ :=
  Trunc.lift (fun e : I ≃ Fin (Fintype.card I) => determinant (A.submatrix e.symm e.symm))
    (by intro e f; rw [determinant_eq,determinant_eq,det_submatrix_equiv_self,
      det_submatrix_equiv_self]) (Fintype.truncEquivFin I)

theorem eval_eq (A : Matrix I I ℤ) : eval A = A.det := by
  unfold eval
  rw [Trunc.eq (Fintype.truncEquivFin I) (Trunc.mk (Fintype.equivFin I)),Trunc.lift_mk,determinant_eq,
    det_submatrix_equiv_self]

def tabulate {α : Type} (f : I → α) : I → α :=
  Trunc.lift (fun e : I ≃ Fin (Fintype.card I) =>
    let q := keep (fun j => f (e.symm j))
    fun i => q (e i)) (by intro e g; simp [keep_eq]) (Fintype.truncEquivFin I)

theorem tabulate_eq {α : Type} (f : I → α) : tabulate f = f := by
  unfold tabulate
  rw [Trunc.eq (Fintype.truncEquivFin I) (Trunc.mk (Fintype.equivFin I)),Trunc.lift_mk]
  simp [keep_eq]

def matrix [Fintype J] [DecidableEq J] (A : Matrix I J ℤ) : Matrix I J ℤ :=
  of (tabulate fun i => tabulate (A i))

theorem matrix_eq [Fintype J] [DecidableEq J] (A : Matrix I J ℤ) : matrix A = A := by
  ext i j
  simp [matrix,tabulate_eq]

def adj (A : Matrix I I ℤ) : Matrix I I ℤ :=
  matrix (of fun i j => eval (A.updateRow j (Pi.single i 1)))

theorem adj_eq (A : Matrix I I ℤ) : adj A = A.adjugate := by
  ext i j
  rw [adj,matrix_eq,of_apply,eval_eq,adjugate_apply]

def solve (A : Matrix I I ℤ) (b : I → ℤ) := tabulate fun i => eval (A.updateCol i b)

theorem solve_eq (A : Matrix I I ℤ) (b : I → ℤ) : solve A b = A.cramer b := by
  funext i
  rw [solve,tabulate_eq,eval_eq,cramer_apply]

end WilliamsSSE.Paper.IntegralDet
