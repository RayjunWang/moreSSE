import Paper.ComparisonValue

/-! # Transporting the interchange to numbered vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {I : Type} [Fintype I] [LinearOrder I] {A : Matrix I I ℕ}
  {q k m n p l : ℕ} {g : I → ℕ} {X Y Z U V W : Matrix I I ℤ}
  {B C : Matrix I I ℕ}

variable {J : Type} [Fintype J] [LinearOrder J]

theorem Under.rename (a : Under A q X) (e : J ≃ I) :
    Under (A.submatrix e e) q (X.submatrix e e) := by
  intro i j t
  rw [← reindex_pow]
  exact a _ _ t

theorem change_power (A : Matrix I I ℕ) (e : J ≃ I) (l : ℕ) :
    ints (A.submatrix e e)^l=(ints A^l).submatrix e e := by
  rw [← ints_pow,← ints_pow,← reindex_pow]
  rfl

theorem Move.rename (a : Move A q X) (e : J ≃ I) :
    Move (A.submatrix e e) q (X.submatrix e e) := by
  obtain ⟨Y,k,p,b⟩ := a.lag
  refine ⟨a.supp.rename e,Y.submatrix e e,k,?_,b.rename e⟩
  change PositiveDelay.Signed ((ints A).submatrix e e) ((ints A).submatrix e e) _ _ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [submatrix_mul_equiv,submatrix_mul_equiv,p.forward]
  · rw [submatrix_mul_equiv,submatrix_mul_equiv,p.reverse]
  · rw [submatrix_mul_equiv,p.first];exact (change_power ..).symm
  · rw [submatrix_mul_equiv,p.second];exact (change_power ..).symm

theorem Switch.rename (a : Switch A q Z) (e : J ≃ I) :
    Switch (A.submatrix e e) q (Z.submatrix e e) := by
  obtain ⟨W,X,Y,V,l,h,i,j,v,t,rfl⟩ := a
  refine ⟨_,_,_,_,l,h.rename e,i.rename e,j.rename e,v.rename e,?_,?_⟩
  · simp only [submatrix_mul_equiv,t,change_power]
  · simp only [submatrix_mul_equiv]

theorem Switch.primitive (a : Switch A q Z) (h : PrimitiveGraph A)
    (p : Admissible A A Z) : Lifts A A Z := by
  let e := Recognize.labels I
  obtain ⟨v,b⟩ := p.rename e e
  obtain ⟨c,r,t⟩ := (a.rename e).zero (Prescription.compareLevel (Fintype.card I))
  exact b.mp (r.lifts (Corners.prim_change h e) v t)

end WilliamsSSE.Paper.Comparison
end
