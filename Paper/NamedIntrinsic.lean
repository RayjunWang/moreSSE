import Paper.NamedIndex
import Paper.ObstructionGroup

/-! # The primitive index in the relative kernel with column signs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
variable {h : 0 < N}

def orderedImage (h : 0 < N) (A : Mat m m) :=
  (imageGroup A N).map (Obstruction.read h).toAddMonoidHom

theorem orderedImage_iff {z : Obstruction.Kernel h} :
    z ∈ orderedImage h A ↔ ∃ (e : D A ≃ₗ[ℤ] D A) (p : Ordered e),
      Obstruction.read h (-vector N (e:=e) p.1) = z := by
  constructor
  · rintro ⟨x,w,rfl⟩
    have j : -x ∈ imageGroup A N := (imageGroup A N).neg_mem w
    obtain ⟨e,p,u⟩ := j
    exact ⟨e,p,by rw [vector_unique (vector_spec N p.1) u,neg_neg];rfl⟩
  rintro ⟨e,p,rfl⟩
  exact ⟨_,(imageGroup A N).neg_mem
    (show vector N p.1 ∈ imageGroup A N from ⟨e,p,vector_spec N p.1⟩),rfl⟩

theorem intrinsic_index (h : 0 < N) (p : PrimitiveGraph A) (t : SG.Tail A N) :
    Nat.card (Partners.Fibre A) = (Obstruction.periodic h A ⊔ orderedImage h A).index := by
  rw [primitive_index p t,Obstruction.periodic,orderedImage,← AddSubgroup.map_sup]
  exact (AddSubgroup.index_map_equiv _ (Obstruction.read h)).symm

end WilliamsSSE.Paper.Named
end
