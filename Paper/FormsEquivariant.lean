import Paper.FormsActionCover

/-! # Testing equivariance with a finite action tuple -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms.IntegralAction
open Module Matrix WilliamsSSE.Lattice WilliamsSSE.Order
open WilliamsSSE.Paper.Forms
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
variable {s n g : ℕ} {o : Basis (Fin s) ℚ E} {h : Integral Λ.toAddSubgroup o}
variable {M P : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup P] [Module Λ P]
variable {b : Basis (Fin n) ℤ M} {d : Basis (Fin n) ℤ P} {A U : Square n}

def rep (Λ : Subring E) {M : Type} [AddCommGroup M] [Module Λ M]
    (b : Basis (Fin n) ℤ M) : Λ →+* Square n :=
  (LinearMap.toMatrixAlgEquiv b).toRingHom.comp (Algebra.lsmul ℤ ℤ M).toRingHom

def input (h : Integral Λ.toAddSubgroup o) (b : Basis (Fin n) ℤ M) :
    Tuple (Option (Fin s)) n := data h (rep Λ b)

omit [Algebra ℚ E] in
theorem rep_eq (b : Basis (Fin n) ℤ M) (x : Λ) :
    rep Λ b x = LinearMap.toMatrix b b ((Algebra.lsmul ℤ ℤ M) x) := rfl

theorem law (p : Arrow (input h b) (input h d) A U) (x : Λ) :
    rep Λ b x * A = A * rep Λ d x := by
  obtain ⟨u,rfl⟩ := expand_in_order h x
  simp only [map_sum,map_zsmul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm]
  exact congrArg (u i • ·) (p.law (some i))

theorem equivariant (p : Arrow (input h b) (input h d) A U) (x : Λ) (v : P) :
    Matrix.toLin d b A (x • v) = x • Matrix.toLin d b A v := by
  have e := congrArg (Matrix.toLin d b) (law p x)
  rw [rep_eq,rep_eq,Matrix.toLin_mul d b b,Matrix.toLin_mul d d b,
    Matrix.toLin_toMatrix,Matrix.toLin_toMatrix] at e
  exact DFunLike.congr_fun e.symm v

theorem cancel (b : Basis (Fin n) ℤ M) (d : Basis (Fin n) ℤ P)
    (e : A*U=1) (x : M) : Matrix.toLin d b A (Matrix.toLin b d U x) = x := by
  have t := congrArg (Matrix.toLin b b) e
  rw [Matrix.toLin_one,Matrix.toLin_mul b d b] at t
  exact DFunLike.congr_fun t x

def toEquiv (p : Arrow (input h b) (input h d) A U) : P ≃ₗ[Λ] M where
  toFun := Matrix.toLin d b A
  invFun := Matrix.toLin b d U
  map_add' := map_add _
  map_smul' := equivariant p
  left_inv := cancel d b p.right
  right_inv := cancel b d p.left

end WilliamsSSE.Paper.Forms.IntegralAction
end
