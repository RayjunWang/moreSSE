import Paper.StripShape

/-! # Recovering rectangular products on successive levels -/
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

theorem segment (d : ℕ) {p q : ℕ} {e : Fin p → I} {f : Fin q → I}
    (h : AtLevel D.level a e) (g : AtLevel D.level (a+(d+1)) f) (b : a+(d+1) ≤ k) :
    Products ((D.R*D.S).submatrix e e) ((D.S*D.R).submatrix f f)
      (d+1) ((D.R^(d+1)).submatrix e f) ((D.S^(d+1)).submatrix f e) := by
  induction d generalizing a p e with
  | zero =>
    simp only [zero_add,pow_one] at g ⊢
    refine .step (g.contract _ _ ?_) (h.contract _ _ ?_)
    · intro i j _ x _
      rw [D.up x,h.here]
    · intro i j _ x _
      have r := D.down x
      rw [g.here] at r
      omega
  | succ d ih =>
    obtain ⟨l,u,w⟩ := at_level D.level (a+1)
    have y := ih w
      (by rw [show a+1+(d+1) = a+(d+1+1) by omega];exact g : AtLevel D.level ((a+1)+(d+1)) f) (by omega)
    have mid : (D.R*D.S).submatrix u u = (D.S*D.R).submatrix u u := by
      ext i j
      exact D.middle (i:=u i) (by rw [w.here];omega) (by rw [w.here];omega) _
    rw [mid] at y
    have q : D.R.submatrix e u * D.S.submatrix u e = (D.R*D.S).submatrix e e :=
      w.contract _ _ fun i j _ t _ => (D.up t).trans (by rw [h.here])
    have r : D.S.submatrix u e * D.R.submatrix e u = (D.S*D.R).submatrix u u := by
      apply h.contract
      intro i j _ t _
      have v := D.down t
      rw [w.here] at v
      omega
    rw [← q]
    rw [← r] at y
    have z := Products.cons (D.R.submatrix e u) (D.S.submatrix u e) y
    rw [w.contract D.R (D.R^(d+1)) (fun i j _ t _ => (D.up t).trans (by rw [h.here])),
        w.contract (D.S^(d+1)) D.S (fun _ j i _ t => (D.down t).trans (by rw [h.here]))] at z
    rw [pow_succ' D.R,pow_succ D.S]
    exact z

theorem products (h : 0 < k) : Products A B k D.front D.rear := by
  cases k with
  | zero => exact (Nat.lt_irrefl 0 h).elim
  | succ k =>
    have s := D.segment k (f:=D.right) D.lo (by simpa only [zero_add] using D.hi) (by omega)
    rw [D.start h,D.finish h] at s
    rwa [front,rear,select,select]
end Diagram

end WilliamsSSE.Paper.Strip
end
