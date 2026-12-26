import Paper.PrescribeReduce
import Paper.OracleComplete

/-! # Passing a primitive signed test between arbitrary finite types and numbered vertices -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}

variable {L : Type} [Fintype K] [Fintype L] [LinearOrder K] [LinearOrder L]

omit [LinearOrder J] [LinearOrder L] [Fintype J] [Fintype L] in
theorem rename_eq (e : K ≃ I) (f : L ≃ J) (u : ints U = ints A^k * X) :
    ints (U.submatrix e f) = ints (A.submatrix e e)^k * X.submatrix e f := by
  rw [← ints_pow,← reindex_pow]
  change (ints U).submatrix e f = (ints (A^k)).submatrix e e * X.submatrix e f
  rw [Matrix.submatrix_mul_equiv,ints_pow,u]

theorem Admissible.rename (w : Admissible A B X) (e : K ≃ I) (f : L ≃ J) :
    Admissible (A.submatrix e e) (B.submatrix f f) (X.submatrix e f) ∧
    (Lifts (A.submatrix e e) (B.submatrix f f) (X.submatrix e f) ↔ Lifts A B X) := by
  obtain ⟨k,U,V,l,r,v⟩ := w.witness
  have q := rename_eq e f v
  refine ⟨⟨?_,k,_,_,_,Corners.lag_change r e f,q⟩,?_⟩
  · change (ints A).submatrix e e * _ = _ * (ints B).submatrix f f
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,w.intertwines]
  rw [lift_iff q,lift_iff v]
  exact ⟨Realizes.undo e f,fun x => x.change e f⟩

abbrev Numbered := ∀ {m n : ℕ}, Signed.Mat m m → Signed.Mat n n → Pivot.Z m n → Bool

def GoodNumbered (test : Numbered) :=
  ∀ {m n : ℕ} {A : Signed.Mat m m} {B : Signed.Mat n n} {X : Pivot.Z m n},
    PrimitiveGraph A → PrimitiveGraph B → Admissible A B X → (test A B X = true ↔ Lifts A B X)

def relabel (test : Numbered) : Test := fun {I J} _ _ _ _ A B X =>
  let e := Recognize.labels I
  let f := Recognize.labels J
  test (A.submatrix e e) (B.submatrix f f) (X.submatrix e f)

theorem correct_relabel {t : Numbered} (p : GoodNumbered t) : Correct (relabel t) := by
  intro I J _ _ _ _ A B X a b w
  let e := Recognize.labels I
  let f := Recognize.labels J
  have h := w.rename e f
  exact (p (Corners.prim_change a e) (Corners.prim_change b f) h.1).trans h.2

end WilliamsSSE.Paper.Prescription
