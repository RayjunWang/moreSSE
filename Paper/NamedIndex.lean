import Paper.NamedColumns
import Paper.AffineAlgorithm

/-! # The primitive index is the index of the sum of the two indicated subgroups -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}

theorem ordered_image : imageGroup A N ≤ Partners.stabilizer A N := by
  rintro v ⟨e,o,h⟩
  obtain ⟨x,f⟩ := o.representative
  have u := vector_spec N (equiv_stationary (action x))
  have a := vector_class N (action x)
  have j := (rep_models x).unique f
  have h' : VectorOf N (equiv (action x)).toLinearMap v := by rw [j];exact h
  rw [vector_unique u h'] at a
  exact ⟨action x,a.symm⟩

theorem stabilizer_eq (A : Mat m m) (N : ℕ) :
    Partners.stabilizer A N=SG.group A N ⊔ imageGroup A N := by
  apply le_antisymm _ (sup_le Partners.contains ordered_image)
  rintro u ⟨x,h⟩
  let v := vector N (equiv_stationary x)
  have a : v ∈ imageGroup A N := ⟨equiv x,ordered_equiv x,vector_spec N (equiv_stationary x)⟩
  have b : u-v ∈ SG.group A N := by
    rw [← QuotientAddGroup.eq_zero_iff,QuotientAddGroup.mk_sub,← h]
    exact sub_eq_zero.mpr (vector_class N x).symm
  exact AddSubgroup.mem_sup.mpr ⟨u-v,b,v,a,sub_add_cancel u v⟩

theorem primitive_index (p : PrimitiveGraph A) (t : SG.Tail A N) :
    Nat.card (Partners.Fibre A) = (SG.group A N ⊔ imageGroup A N).index := by
  rw [← stabilizer_eq,Saturation.index p t]

end WilliamsSSE.Paper.Named
end
