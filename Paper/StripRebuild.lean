import Paper.StripBoundary

/-! # Reversing the simultaneous factorization -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Layered
variable {D : Diagram I A B k} {f : Layered D} {c : ℕ}

namespace Patch
variable {T : Type} [Fintype T] (p : f.Patch d c T)


theorem mixed : D.R * p.downCol + term B D.right f.right d T =
    D.S * p.upCol + term A D.left f.left d T := by
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply]
  cases j with
  | inl u =>
    rw [term_on,term_on]
    have q := congrArg (fun Z => Z i u.val) D.balance
    simp only [Matrix.add_apply,Matrix.mul_apply] at q
    exact q
  | inr t =>
    rw [term_off,term_off,add_zero,add_zero]
    have q := congrArg (fun Z => Z i t) p.equal
    simp only [Matrix.mul_apply] at q
    exact q

theorem balanced : p.upNew * p.downNew + supported (keep d T D.right f.right) B =
    p.downNew * p.upNew + supported (keep d T D.left f.left) A := by
  have q := congrArg (fun Z => p.carry * Z) p.mixed
  simp only [Matrix.mul_add,p.carry_term] at q
  rw [upNew,downNew,Matrix.mul_assoc p.carry p.upCol,Matrix.mul_assoc p.carry p.downCol,← Matrix.mul_assoc p.upCol,
    ← Matrix.mul_assoc p.downCol,p.facR,p.facS]
  exact q

def rebuild : Diagram (f.Space d T) A B k where
  level := D.level ∘ p.old
  bound _ := D.bound _
  left := keep d T D.left f.left
  right := keep d T D.right f.right
  lo := p.at_boundary _ _ D.lo (.inl rfl)
  hi := p.at_boundary _ _ D.hi (.inr rfl)
  R := p.upNew
  S := p.downNew
  up := by
    intro i j x
    obtain ⟨u,g,h⟩ := pos_mul.mp x
    exact (D.up (p.top_pos h)).trans (congrArg Nat.succ (p.equal_data g).2.1)
  down := by
    intro i j x
    obtain ⟨u,g,h⟩ := pos_mul.mp x
    exact (p.equal_data g).2.1.symm.trans (D.down (p.bot_pos h))
  balance := p.balanced

theorem forward {i j : f.Space d T} (z : 0 < (p.rebuild.R+p.rebuild.S) i j) :
    ∃ u, 0 < p.carry i u ∧ 0 < (D.R+D.S) u (p.old j) := by
  change 0 < (p.carry * p.upCol + p.carry * p.downCol) i j at z
  rw [← Matrix.mul_add] at z
  obtain ⟨u,x,y⟩ := pos_mul.mp z
  refine ⟨u,x,?_⟩
  simp only [Matrix.add_apply] at y ⊢
  rcases Nat.lt_or_ge 0 (p.upCol u j) with a|a
  · exact Nat.add_pos_left (p.top_pos a) _
  · exact Nat.add_pos_right _ (p.bot_pos (i:=u) (j:=j) (by omega))

end Patch

end Layered

end WilliamsSSE.Paper.Strip
end
