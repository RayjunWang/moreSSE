import Paper.OracleFinite
import Paper.DelayTest

/-! # An unconditional executable predicate for an integral rectangle -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}


def labels (I : Type) [Fintype I] [LinearOrder I] : Fin (Fintype.card I) ≃ I :=
  (Finset.univ.orderIsoOfFin card_univ).toEquiv.trans
    { toFun := Subtype.val
      invFun := fun i => ⟨i,mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def oracle : Oracle := fun {I J} _ _ _ _ A B U =>
  test (A.submatrix (labels I) (labels I)) (B.submatrix (labels J) (labels J))
    (U.submatrix (labels I) (labels J))

theorem correct : OracleOK oracle := by
  intro I J _ _ _ _ A B U V k x y p
  let e := labels I
  let f := labels J
  exact (accurate (Corners.prim_change x e) (Corners.prim_change y f)
    (Corners.lag_change p e f)).trans
      ⟨Realizes.undo e f,fun h => h.change e f⟩

open Words.Delay
def existsAt (A : Mat m m) (B : Mat n n) (R : Z m n) : Bool :=
  checkWord oracle A B R

theorem at_some_length {R : Z m n} :
    existsAt A B R = true ↔ ∃ k, Possible A B R k := by
  rw [existsAt,word_decision correct,requested_iff]
  constructor
  · rintro ⟨k,a,P,Q,w,g⟩
    exact ⟨k,a,P,Q,w,g⟩
  · rintro ⟨k,a,P,Q,w⟩
    exact ⟨k,a,P,Q,w.word,w.eq⟩

end WilliamsSSE.Paper.Recognize
