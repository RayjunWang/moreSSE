import Paper.PrescribeExecute
import Paper.ImageCompare

/-! # Substitution of any implementation of the signed periodic test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Paper.Pivot (Z Small)
open WilliamsSSE.Signed (Mat Chain)
variable {m n a b N t k l : ℕ} {A : Mat m m} {B : Mat n n} {X : Z m n}

open IntegerAlgorithm (bitBound bitBound_ok)
abbrev bitsFor (A : Mat m m) (B : Mat n n) (X : Z m n) :=
  comparisonBits m n (bitBound (ints A)) (bitBound (ints B)) (bitBound X)

def testsWord (test : Numbered) :=
  ∀ {m n : ℕ} {A : Mat m m} {B : Mat n n} {X : Z m n},
    PrimitiveGraph A → PrimitiveGraph B →
    ImageBasis.Path (max m n) (bitsFor A B X) (ints A) (ints B) X
      (comparisonLag m n (bitBound X) + comparisonLag m n (bitBound X)) →
    ∀ z : SG.Vector (compareLevel m), Chain (SG.rule _) (ints A) (ints B) X z →
      (test A B X = true ↔ z ∈ SG.group A (compareLevel m))

theorem signed_reduction {test : Numbered} (h : testsWord test) :
    verify (relabel test) A B X = true ↔ Requested A B X := by
  apply verify_iff
  apply correct_relabel
  intro m n A B X a b w
  obtain ⟨p,z,v,k⟩ := comparison a b w (bitBound_ok _) (bitBound_ok _) (bitBound_ok _)
  exact (h a b p z v).trans k.symm

open Classical in
def periodic : Numbered := fun {m _n} A B X =>
  decide (∃ z : SG.Vector (compareLevel m),
    Chain (SG.rule _) (ints A) (ints B) X z ∧ z ∈ SG.group A (compareLevel m))

theorem periodic_ok : testsWord periodic := by
  intro m n A B X _ _ _ z v
  classical
  unfold periodic
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨y,k,g⟩
    rwa [← Signed.unique k v]
  exact fun g => ⟨z,v,g⟩

theorem periodic_iff (A : Mat m m) (B : Mat n n) (X : Z m n) :
    verify (relabel periodic) A B X = true ↔ Requested A B X :=
  signed_reduction periodic_ok

end WilliamsSSE.Paper.Prescription
end
