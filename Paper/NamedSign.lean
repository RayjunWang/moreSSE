import Paper.Prescribed
import Paper.PrimitiveCut

/-! # Forgetting the overall sign of a signed representative -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}

def Either (X Y : ZMat m n) := X=Y ∨ X= -Y

theorem Either.symm {W : ZMat m n} (h : Either X W) : Either W X :=
  h.elim (fun p => Or.inl p.symm) (fun p => Or.inr (by rw [p,neg_neg]))

theorem Either.trans {W R : ZMat m n} (h : Either X W) (g : Either W R) : Either X R := by
  rcases h with rfl|rfl
  · exact g
  rcases g with rfl|rfl <;> simp [Either]

theorem Either.mul {W : ZMat m n} {R : ZMat n p} (h : Either X W) (g : Either Z R) :
    Either (X*Z) (W*R) := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;>
    simp [Either,Matrix.neg_mul,Matrix.mul_neg]

theorem Either.pos {T : Mat m n} (h : Either (ints U) (ints T)) : U=T := by
  rcases h with e|e
  · exact ints_inj e
  ext i j
  have z := congrFun (congrFun e i) j
  rw [ints_apply,neg_apply,ints_apply] at z
  omega

theorem Either.later (h : Either (ints A^i*X) (ints U)) (j : ℕ) :
    Either (ints A^(j+i)*X) (ints (A^j*U)) := by
  rw [pow_add,Matrix.mul_assoc,ints_mul,ints_pow]
  exact Either.mul (.inl rfl) h

end WilliamsSSE.Paper.Named
end
