import Paper.PrescribeLabels
import Paper.DeleteBudget

/-! # One executable instantiation and its primitive query bounds -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Paper.Pivot (Z Small)
open WilliamsSSE.Signed (Mat Chain)
variable {m n a b N t k l : ℕ} {A : Mat m m} {B : Mat n n} {X : Z m n}

def known : Numbered := fun A B X => checkWord Recognize.oracle A B X

theorem known_ok : GoodNumbered known := by
  intro m n A B X _ _ w
  change checkWord Recognize.oracle A B X = true ↔ Lifts A B X
  rw [word_decision Recognize.correct]
  unfold Requested Lifts
  simp only [intertwine w.intertwines]

def execute (A : Mat m m) (B : Mat n n) (X : Z m n) := verify (relabel known) A B X

theorem execute_iff (A : Mat m m) (B : Mat n n) (X : Z m n) :
    execute A B X = true ↔ Requested A B X :=
  verify_iff (correct_relabel known_ok)

theorem faithful {f : Test} (x : ∀ i j, A i j ≤ 2^a) (y : ∀ i j, B i j ≤ 2^a)
    (u : Width X t)
    (e : Agree (m+n) (queryHeight (m+n) a) (queryWidth (m+n) a (PosLag.frontBits n a t))
      f (relabel known)) :
    verify f A B X = true ↔ Requested A B X := by
  rw [whole x y u e]
  exact execute_iff A B X

end WilliamsSSE.Paper.Prescription
