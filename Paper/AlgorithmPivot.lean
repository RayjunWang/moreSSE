import Paper.DetAll
import Paper.PivotGreedy

/-! # Computing the bordered pivot by inspecting row-column pairs -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegerAlgorithm
open Matrix Finset
open _root_.WilliamsSSE.Paper.IntegralDet (tabulate tabulate_eq matrix matrix_eq)
open WilliamsSSE.Paper.Pivot (Panel Z)
variable {m n a b t r : ℕ} {δ : ℤ}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {R Y : Z m n} {W V : Z n m}

def search (p : Panel m n) (Y : Z m n) :=
  ((List.finRange m).product (List.finRange n)).find? fun a =>
    decide (IntegralDet.determinant ((p.grow a).block Y) ≠ 0)

theorem search_eq (p : Panel m n) (Y : Z m n) : search p Y = p.next Y := by
  simp only [search,IntegralDet.determinant_eq,Panel.next]

def extend (Y : Z m n) (p : Panel m n) : ℕ → Panel m n
  | 0 => p
  | k+1 =>
    match search p Y with
    | none => p
    | some v => extend Y (p.grow v) k

theorem extend_eq (Y : Z m n) (p : Panel m n) (k : ℕ) :
    extend Y p k = Pivot.greedy Y p k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [extend,Pivot.greedy,search_eq]
    cases p.next Y with
    | none => rfl
    | some _ => exact ih _

def pivot (Y : Z m n) :=
  let p := extend Y (Panel.empty m n) m
  let U := matrix (p.block Y)
  let V := IntegralDet.adj U
  (matrix (Pivot.embed p.rows p.cols V),IntegralDet.determinant U)

theorem pivot_eq (Y : Z m n) : pivot Y = Pivot.selectedInverse Y := by
  rw [pivot,extend_eq]
  simp only [matrix_eq,IntegralDet.adj_eq,IntegralDet.determinant_eq,
    Pivot.selectedInverse,Pivot.select]
  rfl

end WilliamsSSE.Paper.IntegerAlgorithm
