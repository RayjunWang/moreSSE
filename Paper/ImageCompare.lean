import Paper.ImageLiteral
import Paper.ImageCriterion
import Paper.AlgorithmStationary

/-! # Explicit polynomial bounds for signed witnesses to the primitive comparison -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Paper.Pivot (Z Small)
open WilliamsSSE.Signed (Mat Chain)
variable {m n a b N t k l : ℕ} {A : Mat m m} {B : Mat n n} {X : Z m n}

open ImageBasis (Path wordBits)
def compareLevel (m : ℕ) := Primitive.cutoff (m*m+m*m)
def comparisonLag (m n t : ℕ) := PosLag.lag m n t
def comparisonBits (m n a b t : ℕ) := wordBits m n a b t (comparisonLag m n t)

theorem Admissible.path (w : Admissible A B X) (u : Small a (ints A))
    (v : Small b (ints B)) (x : Small t X) :
    Path (max m n) (comparisonBits m n a b t) (ints A) (ints B) X
      (comparisonLag m n t + comparisonLag m n t) := by
  obtain ⟨Y,h,_⟩ := Stationary.specified_inverse u v x w.stationary
  exact ImageBasis.signed u v x h (by unfold comparisonLag PosLag.lag PosLag.right; omega)

theorem comparison (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (w : Admissible A B X) (u : Small a (ints A)) (v : Small b (ints B)) (x : Small t X) :
    Path (max m n) (comparisonBits m n a b t) (ints A) (ints B) X
      (comparisonLag m n t + comparisonLag m n t) ∧
    ∃ z : SG.Vector (compareLevel m), Chain (SG.rule _) (ints A) (ints B) X z ∧
      (Lifts A B X ↔ z ∈ SG.group A (compareLevel m)) := by
  have g := w.path u v x
  obtain ⟨z,h⟩ := g.evaluate (SG.rule (compareLevel m))
  exact ⟨g,z,h,primitive_test ha hb w h⟩

end WilliamsSSE.Paper.Prescription
end
