import Paper.NamedOnto

/-! # Multiplying the number of strong classes by the realized index -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SplitIndex
open Williams Williams.Components Stationary
open WilliamsSSE.Signed (Mat)
variable {m N d : ℕ} {A : Mat m m}
open scoped Fin.CommRing

def image (A : Mat m m) (N : ℕ) : AddSubgroup (Values A N) :=
  (character A N).range.toAddSubgroup

theorem classes (a : PrimitiveGraph A) (h : SG.Tail A N) :
    Nat.card (Partners.Fibre A) = (image A N).index := by
  have e : Partners.stabilizer A N =
      (image A N).comap (QuotientAddGroup.mk' (SG.group A N)) := by
    ext x
    exact Iff.rfl
  rw [Saturation.index a h,e]
  exact AddSubgroup.index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective _)

def subgroup (A : Mat m m) (N : ℕ) : Subgroup (automorphisms A) :=
  (character A N).ker.map (realizeEquiv A).toMonoidHom

theorem word_iff (a : PrimitiveGraph A) (h : SG.Tail A N) (x : automorphisms A) :
    x ∈ subgroup A N ↔ WordAction x.val := by
  obtain ⟨y,rfl⟩ := (realizeEquiv A).surjective x
  change (∃ z, z ∈ (character A N).ker ∧ realizeEquiv A z = realizeEquiv A y) ↔
    WordAction (equiv y)
  simp only [(realizeEquiv A).injective.eq_iff,exists_eq_right,ker_iff a h,action_realized]

theorem product (a : PrimitiveGraph A) (h : SG.Tail A N) :
    Nat.card (Partners.Fibre A) * (subgroup A N).index = Nat.card (Values A N) := by
  have e : (subgroup A N).index = Nat.card (image A N) := by
    rw [show (subgroup A N).index = (character A N).ker.index from
      Subgroup.index_map_equiv _ (realizeEquiv A),Subgroup.index_ker]
    rfl
  rw [classes a h,e,AddSubgroup.index_mul_card]

end WilliamsSSE.Paper.SplitIndex
end
