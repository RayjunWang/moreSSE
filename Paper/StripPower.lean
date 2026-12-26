import Paper.StripShape

/-! # Straight paths and returns along a strip -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Diagram
variable [DecidableEq I] (D : Diagram I A B k)

def dual (D : Diagram I A B k) : Diagram I Aᵀ Bᵀ k where
  level := D.level
  bound := D.bound
  left := D.left
  right := D.right
  lo := D.lo
  hi := D.hi
  R := D.Sᵀ
  S := D.Rᵀ
  up := fun i j h => D.down (i:=j) (j:=i) h
  down := fun i j h => D.up (i:=j) (j:=i) h
  balance := by
    simpa only [supported,transpose_add,transpose_mul,transpose_transpose,Matrix.mul_assoc]
      using congrArg Matrix.transpose D.balance

def go (d : ℕ) := inc D.left * D.R^d
def come (d : ℕ) := D.S^d * (inc D.left)ᵀ

theorem go_zero : D.go 0 = inc D.left := by rw [go,pow_zero,Matrix.mul_one]
theorem come_zero : D.come 0 = (inc D.left)ᵀ := by rw [come,pow_zero,Matrix.one_mul]

theorem go_succ (d : ℕ) : D.go (d+1) = D.go d * D.R := by
  rw [go,go,pow_succ,Matrix.mul_assoc]

theorem come_succ (d : ℕ) : D.come (d+1) = D.S * D.come d := by
  rw [come,come,pow_succ',Matrix.mul_assoc]

theorem dual_go (d : ℕ) : D.dual.go d = (D.come d)ᵀ := by
  rw [come,transpose_mul,transpose_pow,transpose_transpose]
  rfl

theorem go_level {j : I} {i : Fin m} (p : 0 < D.go d i j) : D.level j = d := by
  induction d generalizing j with
  | zero =>
    rw [D.go_zero] at p
    have e : D.left i = j := by by_contra s; simp [inc,s] at p
    rw [← e,D.lo.here]
  | succ d ih =>
    rw [D.go_succ] at p
    obtain ⟨u,b,q⟩ := pos_mul.mp p
    rw [D.up q,ih b]

theorem come_level {j : I} {i : Fin m} (p : 0 < D.come d j i) : D.level j = d := by
  have q : 0 < D.dual.go d i j := by rw [D.dual_go];exact p
  exact D.dual.go_level q

theorem balance_after (h : 0 < d) (p : d < k) :
    D.go d * (D.R*D.S) = D.go d * (D.S*D.R) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro v _
  by_cases b : D.go d i v = 0
  · rw [b,zero_mul,zero_mul]
  have t := D.go_level (Nat.pos_of_ne_zero b)
  rw [D.middle (i:=v) (by omega) (by omega)]

theorem bounce (h : d < k) : D.go (d+1) * D.S = A * D.go d := by
  induction d with
  | zero => rw [go_succ,go_zero,Matrix.mul_assoc,D.edge_left h]
  | succ d ih =>
    rw [go_succ,Matrix.mul_assoc,D.balance_after (Nat.succ_pos d) h,← Matrix.mul_assoc,
      ih (by omega),Matrix.mul_assoc,← go_succ]

theorem returns (h : d ≤ k) : D.go d * D.come d = A^d := by
  induction d with
  | zero => rw [go_zero,come_zero,inc_unit D.lo.inj,pow_zero]
  | succ d ih =>
    rw [come_succ,← Matrix.mul_assoc,D.bounce h,Matrix.mul_assoc,ih (by omega),pow_succ']


end Diagram

end WilliamsSSE.Paper.Strip
end
