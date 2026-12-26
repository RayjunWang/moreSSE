import Paper.LatticeMatrix

/-! # A basis-free character on finite free abelian groups -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {A U V : End ℤ M} {B Y Z : End ℤ H}
  {x : M →ₗ[ℤ] H} {y : H →ₗ[ℤ] M}
  {p : Basis (Fin n) ℤ M} {q : Basis (Fin m) ℤ H}
variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ H] [Module.Finite ℤ H]

def theta (N : ℕ) (A U : End ℤ M) := read N (finBasis ℤ M) A U

omit [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ H] [Module.Finite ℤ H] in
theorem under_equiv (N : ℕ) (p : Basis (Fin n) ℤ M) (q : Basis (Fin m) ℤ H)
    (h : B*Y=Y*B) (t : Z*Y=B^k)
    (f : M ≃ₗ[ℤ] H) (a : ∀ v, f (A v) = B (f v)) (e : ∀ v, f (U v) = Y (f v)) :
    read N q B Y=read N p A U := by
  apply transfer (l:=0) (x:=f.toLinearMap) (y:=f.symm.toLinearMap) N q p h t a _ _ _ e
  · intro v
    apply f.injective
    change f (f.symm (B v)) = f (A (f.symm v))
    rw [f.apply_symm_apply,a,f.apply_symm_apply]
  · intro v
    rw [pow_zero]
    exact f.apply_symm_apply v
  intro v
  rw [pow_zero]
  exact f.symm_apply_apply v

theorem theta_basis (N : ℕ) (p : Basis (Fin n) ℤ M) (h : A*U=U*A) (t : V*U=A^k) :
    theta N A U=read N p A U :=
  under_equiv N p _ h t (.refl ℤ M) (fun _ => rfl) (fun _ => rfl)

theorem theta_equiv (N : ℕ) (h : B*Y=Y*B) (t : Z*Y=B^k)
    (f : M ≃ₗ[ℤ] H) (a : ∀ v, f (A v) = B (f v)) (e : ∀ v, f (U v) = Y (f v)) :
    theta N B Y=theta N A U :=
  under_equiv N _ _ h t f a e

theorem theta_one (N : ℕ) (A : End ℤ M) : theta N A 1=0 := by
  rw [theta,read,toMatrix_one,Upper.value_one]

theorem theta_mul (N : ℕ) (h : A*U=U*A) (t : V*U=A^k)
    {W D : End ℤ M} (a : A*W=W*A) (b : D*W=A^l) :
    theta N A (U*W) = theta N A U + theta N A W := by
  rw [theta,read,toMatrix_mul]
  exact Upper.value_mul N (commuted _ h) (delayed _ t) (commuted _ a) (delayed _ b)

end WilliamsSSE.Paper.LatticeCharacter
end
