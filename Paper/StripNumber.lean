import Paper.StripLimit

/-! # Numbering a bounded diagram by an initial segment -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


omit [Fintype I] in
theorem AtLevel.rename {u : I → ℕ} {b : Fin m → I} (h : AtLevel u a b)
    (e : Fin r ≃ I) : AtLevel (u ∘ e) a (e.symm ∘ b) := by
  refine ⟨e.symm.injective.comp h.inj,fun i => by simp [h.here],?_⟩
  intro j y
  obtain ⟨i,p⟩ := h.onto (e j) y
  exact ⟨i,by simp [p]⟩

omit [Fintype I] in
theorem rename_support (e : Fin r ≃ I) (b : Fin m → I) (X : Mat m m) :
    supported (e.symm ∘ b) X = (supported b X).submatrix e e := by
  ext i j
  have g (a : Fin m) (c : Fin r) : e.symm (b a) = c ↔ b a = e c :=
    e.symm_apply_eq
  simp [supported,Matrix.mul_apply,inc,g]

theorem rename_pow [DecidableEq I] (e : Fin r ≃ I) (X : Rect I I) (k : ℕ) :
    (X.submatrix e e)^k = (X^k).submatrix e e := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    ext i j
    simp [Matrix.one_apply,e.injective.eq_iff]
  | succ k ih => rw [pow_succ,ih,submatrix_mul_equiv,← pow_succ]

namespace Diagram
variable (D : Diagram I A B k) (e : Fin r ≃ I)

def number : Diagram (Fin r) A B k where
  level := D.level ∘ e
  bound _ := D.bound _
  left := e.symm ∘ D.left
  right := e.symm ∘ D.right
  lo := D.lo.rename e
  hi := D.hi.rename e
  R := D.R.submatrix e e
  S := D.S.submatrix e e
  up := fun _ _ h => D.up h
  down := fun _ _ h => D.down h
  balance := by
    rw [submatrix_mul_equiv,submatrix_mul_equiv,rename_support,rename_support]
    change (D.R*D.S+supported D.right B).submatrix e e =
      (D.S*D.R+supported D.left A).submatrix e e
    rw [D.balance]

theorem front_number [DecidableEq I] : (D.number e).front = D.front := by
  rw [front,front,select,select]
  change ((D.R.submatrix e e)^k).submatrix (e.symm ∘ D.left) (e.symm ∘ D.right) = _
  rw [rename_pow]
  ext i j
  simp

theorem rear_number [DecidableEq I] : (D.number e).rear = D.rear := by
  rw [rear,rear,select,select]
  change ((D.S.submatrix e e)^k).submatrix (e.symm ∘ D.right) (e.symm ∘ D.left) = _
  rw [rename_pow]
  ext i j
  simp
end Diagram

variable {D : Diagram I A B k} {c : ℕ}

def Limited.number (f : Limited D c) (e : Fin r ≃ I) : Limited (D.number e) c where
  flag := f.flag ∘ e
  order := (Fintype.card_congr e).le.trans f.order
  up := fun _ _ p h => f.up p h
  down := fun _ _ p h => f.down p h
  fixed := fun i j h => f.fixed (e i) (e j) h

end WilliamsSSE.Paper.Strip
end
