import Paper.DetSeries

/-! # A single Schur complement, including the empty leading block -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.IntegralDet
open Matrix Finset PowerSeries
variable {m n k j l t d N : ℕ}

theorem schur (A : Mat n n) (B : Series n 1) (T : Series 1 n) (U : Series 1 1) :
    (fromBlocks (form A) B T U).det =
      (form A).det * (U 0 0 - (T * geo A * B) 0 0) := by
  let V := fromBlocks (1:Series n n) (-(geo A*B)) (0:Series 1 n) (1:Series 1 1)
  have e : V.det = 1 := by unfold V; rw [det_fromBlocks_zero₂₁,det_one,det_one,mul_one]
  have f : form A * -(geo A*B) + B * (1:Series 1 1) = 0 := by
    rw [Matrix.mul_neg,← Matrix.mul_assoc,geom_mul,Matrix.one_mul,Matrix.mul_one,neg_add_cancel]
  rw [← mul_one (fromBlocks (form A) B T U).det,← e,← Matrix.det_mul]
  unfold V
  rw [fromBlocks_multiply,f,Matrix.mul_one,Matrix.mul_zero,add_zero,
    det_fromBlocks_zero₁₂,det_fin_one,Matrix.mul_one,Matrix.mul_neg,← Matrix.mul_assoc,
    neg_add_eq_sub,Matrix.sub_apply]

def sectionMat (A : Mat (n+1) (n+1)) := A.submatrix Fin.castSucc Fin.castSucc
def finalIndex (n : ℕ) (_ : Fin 1) := Fin.last n
def colBlock (A : Mat (n+1) (n+1)) := A.submatrix Fin.castSucc (finalIndex n)
def rowBlock (A : Mat (n+1) (n+1)) := A.submatrix (finalIndex n) Fin.castSucc
def tip (A : Mat (n+1) (n+1)) := A (Fin.last n) (Fin.last n)

theorem decompose (A : Mat (n+1) (n+1)) :
    (form A).det = (fromBlocks (form (sectionMat A)) (-(X:PS) • base (colBlock A))
      (-(X:PS) • base (rowBlock A)) (form (A.submatrix (finalIndex n) (finalIndex n)))).det := by
  let e : (Fin n ⊕ Fin 1) ≃ Fin (n+1) := finSumFinEquiv
  have left (i : Fin n) : e (Sum.inl i) = i.castSucc := rfl
  have right (i : Fin 1) : e (Sum.inr i) = Fin.last n := by rw [Subsingleton.elim i 0]; rfl
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext (i|i) (j|j)
  · simp [form,base,Matrix.one_apply,sectionMat,left]
  · simp [form,base,colBlock,left,right,finalIndex]
  · simp [form,base,rowBlock,left,right,finalIndex,Ne.symm (Fin.castSucc_ne_last j)]
  · rw [Subsingleton.elim i j]
    simp [form,base,right,finalIndex]

end WilliamsSSE.Paper.IntegralDet
end
