import Paper.StripRebuild

/-! # Both products are invariant under the replacement -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


theorem intertwine [Fintype J] [DecidableEq I] [DecidableEq J]
    (C : Rect I J) (L : Rect J I) (X : Rect I I) (h : C * L = X) (k : ℕ) :
    (L*C)^k * L = L * X^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_assoc,Matrix.mul_assoc L C,h,← Matrix.mul_assoc,ih,
      Matrix.mul_assoc,← pow_succ]

namespace Layered
variable {D : Diagram I A B k} {f : Layered D} {c : ℕ}

namespace Patch
variable {T : Type} [Fintype T] (p : f.Patch d c T)
  [DecidableEq I] [DecidableEq (f.Space d T)]

theorem keeps_front : p.rebuild.front = D.front := by
  change inc (keep d T D.left f.left) * (p.carry*p.upCol)^k *
    (inc (keep d T D.right f.right))ᵀ = inc D.left * D.R^k * (inc D.right)ᵀ
  rw [← p.retained' _ _,← Matrix.mul_assoc, Matrix.mul_assoc (inc _)
    (_^k) p.carry,intertwine _ _ _ p.facR,← Matrix.mul_assoc,p.retained]

theorem keeps_rear : p.rebuild.rear = D.rear := by
  change inc (keep d T D.right f.right) * (p.carry*p.downCol)^k *
    (inc (keep d T D.left f.left))ᵀ = inc D.right * D.S^k * (inc D.left)ᵀ
  rw [← p.retained' _ _,← Matrix.mul_assoc, Matrix.mul_assoc (inc _)
    (_^k) p.carry,intertwine _ _ _ p.facS,← Matrix.mul_assoc,p.retained]

end Patch

end Layered

end WilliamsSSE.Paper.Strip
end
