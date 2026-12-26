import Paper.DetSize
import Paper.DetAll

/-! # Arithmetic counts in the tabulated recurrence

Each length-r dot product is charged r additions and r multiplications.
The factor at index k+2 uses k square products, a row times a square
matrix, and a final dot product. The step also performs one convolution.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.IntegralDet
open Matrix Finset PowerSeries
variable {m n k j l t d N : ℕ}
open WilliamsSSE.Paper.Pivot (Small)
variable {a b : ℕ}

def squareOps (n : ℕ) := n*n*(2*n)
def poweredOps (n k : ℕ) := k*squareOps n
def itemOps (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => poweredOps n k + n*(2*n) + 2*n + 1

def stepOps (n N : ℕ) :=
  ∑ j ∈ range (N+1), (itemOps n j + 2*(j+1))

def cost (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cost N n + stepOps n N

def entryOps (m N : ℕ) := poweredOps m N + m*(2*m) + 2*m + 1 + 2*(N+1)
def budget (m N : ℕ) := (N+1)*entryOps m N

theorem entry_le (g : n ≤ m) (p : j < N+1) :
    itemOps n j + 2*(j+1) ≤ entryOps m N := by
  match j with
  | 0 => unfold entryOps;rw [itemOps];omega
  | 1 => unfold entryOps;rw [itemOps];omega
  | j+2 =>
    unfold entryOps
    rw [itemOps]
    unfold poweredOps squareOps
    have q : j ≤ N := by omega
    gcongr
    omega

theorem step_le (g : n ≤ m) (N : ℕ) : stepOps n N ≤ budget m N := by
  apply le_trans (sum_le_sum (s:=range (N+1)) (fun j h => entry_le g (mem_range.mp h)))
  rw [sum_const,card_range,smul_eq_mul]
  exact le_rfl

theorem cost_le (n N : ℕ) : cost N n ≤ n * budget n N := by
  suffices ∀ m ≥ n, cost N n ≤ n * budget m N from this n le_rfl
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    intro m g
    rw [cost,Nat.succ_mul]
    exact Nat.add_le_add (ih m (by omega)) (step_le (by omega) _)

theorem verified {A : Mat n n} (p : Small t A) :
    determinant A = A.det ∧ cost n n ≤ n * budget n n ∧
      ∀ i, (coefficients n n A i).natAbs ≤ 2^coeffBits n n t n :=
  ⟨determinant_eq A,cost_le n n,coeff_size p le_rfl⟩

end WilliamsSSE.Paper.IntegralDet
end
