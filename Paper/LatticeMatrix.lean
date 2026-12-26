import Paper.UpperBill

/-! # The character in an integral basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {A U V : End ℤ M} {B Y Z : End ℤ H}
  {x : M →ₗ[ℤ] H} {y : H →ₗ[ℤ] M}
  {p : Basis (Fin n) ℤ M} {q : Basis (Fin m) ℤ H}

def read (N : ℕ) (p : Basis (Fin n) ℤ M) (A U : End ℤ M) : SG.Vector N :=
  Upper.value N (A.toMatrix p p) (U.toMatrix p p)

theorem powers (p : Basis (Fin n) ℤ M) (A : End ℤ M) (k : ℕ) :
    (A^k).toMatrix p p=(A.toMatrix p p)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,toMatrix_one]
  | succ k ih => rw [pow_succ,toMatrix_mul,ih,pow_succ]

theorem intertwine (p : Basis (Fin n) ℤ M) (q : Basis (Fin m) ℤ H)
    (e : ∀ v, x (A v) = B (x v)) :
    B.toMatrix q q * x.toMatrix p q = x.toMatrix p q * A.toMatrix p p := by
  have f : B.comp x=x.comp A := LinearMap.ext (fun i => (e i).symm)
  rw [← toMatrix_comp,← toMatrix_comp,f]

theorem inverse_matrix (p : Basis (Fin n) ℤ M) (q : Basis (Fin m) ℤ H)
    (e : ∀ v, y (x v) = (A^k) v) :
    y.toMatrix q p * x.toMatrix p q = (A.toMatrix p p)^k := by
  have f : y.comp x=A^k := LinearMap.ext e
  rw [← toMatrix_comp,f,powers]

theorem commuted (p : Basis (Fin n) ℤ M) (h : A*U=U*A) :
    A.toMatrix p p * U.toMatrix p p = U.toMatrix p p * A.toMatrix p p := by
  rw [← toMatrix_mul,← toMatrix_mul,h]

theorem delayed (p : Basis (Fin n) ℤ M) (t : V*U=A^k) :
    V.toMatrix p p * U.toMatrix p p=(A.toMatrix p p)^k := by
  rw [← toMatrix_mul,t,powers]

theorem transfer (N : ℕ) (q : Basis (Fin m) ℤ H) (p : Basis (Fin n) ℤ M)
    {Z : End ℤ H} (h : B*Y=Y*B) (t : Z*Y=B^k)
    (a : ∀ v, x (A v) = B (x v)) (b : ∀ v, y (B v) = A (y v))
    (c : ∀ v, x (y v)=(B^l) v) (d : ∀ v, y (x v)=(A^l) v)
    (e : ∀ v, x (U v) = Y (x v)) :
    read N q B Y=read N p A U :=
  Upper.value_transport N (commuted q h) (delayed q t)
    (intertwine p q a) (intertwine q p b) (inverse_matrix q p c) (inverse_matrix p q d)
    (intertwine p q e)

end WilliamsSSE.Paper.LatticeCharacter
end
