import Paper.Border

/-! # A scaled inner inverse from any minor of maximal order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Pivot
open Matrix Finset
variable {m n k r t : ℕ}

def embed (u : Fin k → Fin m) (v : Fin k → Fin n) (C : Z k k) : Z n m :=
  (1 : Z n n).submatrix id v * C * (1 : Z m m).submatrix u id

theorem embed_mul (Y : Z m n) (u : Fin k → Fin m) (v : Fin k → Fin n) (C : Z k k) :
    Y * embed u v C * Y = Y.submatrix id v * C * Y.submatrix u id := by
  have el : Y * (1 : Z n n).submatrix id v = Y.submatrix id v :=
    mul_submatrix_one (Equiv.refl _) _ _
  have er : (1 : Z m m).submatrix u id * Y = Y.submatrix u id :=
    one_submatrix_mul _ (Equiv.refl _) _
  rw [embed,Matrix.mul_assoc Y,Matrix.mul_assoc _ _ Y,er,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,el]

theorem scaled (Y : Z m n) (u : Fin k → Fin m) (v : Fin k → Fin n)
    (h : (Y.submatrix u v).det ≠ 0) (p : ¬attainable Y (k+1)) :
    Y * embed u v (Y.submatrix u v).adjugate * Y = (Y.submatrix u v).det • Y := by
  rw [embed_mul]
  ext i j
  let U : Fin k ⊕ Fin 1 → Fin m := Sum.elim u (fun _ => i)
  let V : Fin k ⊕ Fin 1 → Fin n := Sum.elim v (fun _ => j)
  let e : Fin (k+1) ≃ Fin k ⊕ Fin 1 := Fintype.equivOfCardEq (by simp)
  have z : (Y.submatrix U V).det = 0 := by
    rw [← det_submatrix_equiv_self e,submatrix_submatrix]
    by_contra q
    exact p ⟨_,_,q⟩
  let a := fun _ : Fin 1 => i
  let b := fun _ : Fin 1 => j
  have d : Y.submatrix U V = fromBlocks (Y.submatrix u v) (Y.submatrix u b)
      (Y.submatrix a v) (Y.submatrix a b) := by
    ext (x|x) (y|y) <;> rfl
  rw [d] at z
  have t := border h z
  simpa only [Matrix.mul_apply,submatrix_apply,id_eq,a,b,Matrix.smul_apply,smul_eq_mul] using t

end WilliamsSSE.Paper.Pivot
end
