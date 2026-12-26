import Paper.StripMatrix

/-! # Two graded matrices on a finite strip -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

def Up (u : I → ℕ) (R : Rect I I) := ∀ ⦃i j⦄, 0 < R i j → u j = u i + 1
def Down (u : I → ℕ) (S : Rect I I) := ∀ ⦃i j⦄, 0 < S i j → u i = u j + 1

structure Diagram (I : Type) [Fintype I] (A : Mat m m) (B : Mat n n) (k : ℕ) where
  level : I → ℕ
  bound : ∀ i, level i ≤ k
  left : Fin m → I
  right : Fin n → I
  lo : AtLevel level 0 left
  hi : AtLevel level k right
  R : Rect I I
  S : Rect I I
  up : Up level R
  down : Down level S
  balance : R*S + supported right B = S*R + supported left A

namespace Diagram

variable (D : Diagram I A B k)

def front [DecidableEq I] := inc D.left * D.R^k * (inc D.right)ᵀ
def rear [DecidableEq I] := inc D.right * D.S^k * (inc D.left)ᵀ

theorem from_left : inc D.left * D.S = 0 := by
  rw [inc_mul]
  ext i j
  change D.S (D.left i) j = 0
  by_contra h
  have p := D.down (Nat.pos_of_ne_zero h)
  rw [D.lo.here] at p
  omega

theorem into_left : D.R * (inc D.left)ᵀ = 0 := by
  rw [mul_inc]
  ext i j
  change D.R i (D.left j) = 0
  by_contra h
  have p := D.up (Nat.pos_of_ne_zero h)
  rw [D.lo.here] at p
  omega

theorem edge_left (p : 0 < k) : inc D.left * (D.R*D.S) = A * inc D.left := by
  have q := congrArg (fun T => inc D.left * T) D.balance
  change inc D.left * (_ + _) = inc D.left * (_ + _) at q
  have z : inc D.left * supported D.right B = 0 := by
    rw [supported,← Matrix.mul_assoc,← Matrix.mul_assoc,D.lo.disjoint D.hi p.ne,
      Matrix.zero_mul,Matrix.zero_mul]
  rwa [Matrix.mul_add,Matrix.mul_add,z,add_zero,← Matrix.mul_assoc (inc D.left) D.S,
    D.from_left,Matrix.zero_mul,zero_add,support_on A D.lo.inj] at q

def flip : Diagram I B A k where
  level i := k - D.level i
  bound _ := Nat.sub_le _ _
  left := D.right
  right := D.left
  lo := ⟨D.hi.inj,fun i => by rw [D.hi.here, Nat.sub_self],
    fun i h => D.hi.onto _ (by have := D.bound i; omega)⟩
  hi := ⟨D.lo.inj,fun i => by rw [D.lo.here,Nat.sub_zero],
    fun i h => D.lo.onto _ (by have := D.bound i; omega)⟩
  R := D.S
  S := D.R
  up := by
    intro i j h
    dsimp only
    have := D.bound i
    have := D.down h
    omega
  down := by
    intro i j h
    dsimp only
    have := D.bound j
    have := D.up h
    omega
  balance := D.balance.symm

theorem middle {i : I} (h : 0 < D.level i) (b : D.level i < k) (j : I) :
    (D.R*D.S) i j = (D.S*D.R) i j := by
  have a : supported D.left A i j = 0 := by
    by_contra e
    obtain ⟨r,er⟩ := (support_entry _ _ (Nat.pos_of_ne_zero e)).1
    rw [← er,D.lo.here] at h
    omega
  have t : supported D.right B i j = 0 := by
    by_contra e
    obtain ⟨r,er⟩ := (support_entry _ _ (Nat.pos_of_ne_zero e)).1
    rw [← er,D.hi.here] at b
    omega
  have q := congrArg (fun X : Rect I I => X i j) D.balance
  simpa [a,t] using q

theorem start (b : 0 < k) : (D.R*D.S).submatrix D.left D.left = A := by
  rw [← select, D.edge_left b,Matrix.mul_assoc, inc_unit D.lo.inj, Matrix.mul_one]

theorem finish (b : 0 < k) : (D.S*D.R).submatrix D.right D.right = B :=
  D.flip.start b

end Diagram

end WilliamsSSE.Paper.Strip
end
