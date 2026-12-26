import Paper.OracleBounds

/-! # Deciding the hypotheses of a finite obstruction table -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}


def thinCheck {h : ℕ} {R : Type} (t : Expansion h R) : Decidable (Thin t) := by
  unfold Thin Function.Injective
  infer_instance

def triangleCheck (z : Tables.Data) (q b : ℕ) : Decidable (TriangleOK z q b) := by
  apply allBelow; intro m
  apply allBelow; intro n
  apply allBelow; intro k
  apply matrixAll; intro P
  apply matrixAll; intro Q
  apply matrixAll; intro T
  infer_instance

def domainCheck (z : Tables.Data) (q b : ℕ) (L : List ℕ) : Decidable (DomainOK z q b L) := by
  apply allBelow; intro m
  apply allBelow; intro n
  apply matrixAll; intro P
  apply matrixAll; intro Q
  infer_instance

instance acceptCheck (e : Book) : Decidable (Accept e) := by
  letI := thinCheck (expansion e.1 (Tables.Ring e))
  letI := triangleCheck e.1 e.2.2.1 e.2.2.2
  letI := domainCheck e.1 e.2.2.1 e.2.2.2 e.2.1
  unfold Accept
  infer_instance

def verdict (e : Book) : Law (Tables.Ring e) :=
  if h : Accept e then active e h else emptyLaw _

theorem verdict_eq (e : Book) : verdict e = Tables.inspect e := by
  by_cases h : Accept e
  · rw [verdict,dif_pos h,inspect_yes h]
  rw [verdict,dif_neg h,inspect_no h]

end WilliamsSSE.Paper.Recognize
