import Paper.JointOrbit
import Paper.LagMatching

/-! # Simultaneous tests of a self-action on every marked partner -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SelfAction
open Williams Williams.PositiveDelay Williams.Components Matrix _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Linear (Lifts natural_iff postpone concat)
variable {m n p k l j q i N b d K : ℕ} {A : Mat m m} {B : Mat n n}
  {U V W Y : Mat m m} {X Z : Matrix (Fin m) (Fin m) ℤ} {E : Type}

abbrev SignedSquare (m : ℕ) := Matrix (Fin m) (Fin m) ℤ

/-- A right factor passes if the product acts trivially on every mark. -/
def view (A : Mat m m) (X : SignedSquare m) : Set (SignedSquare m) :=
  {Z | ∀ x : Mark A, Lifts x.B x.B (ints x.V * (X * Z) * ints x.U)}

theorem cast_mark (x : Mark A) :
    Williams.PositiveDelay.Signed (ints A) (ints x.B) (ints x.U) (ints x.V) x.n where
  forward := by rw [← ints_mul,← ints_mul,x.lag.left]
  reverse := by rw [← ints_mul,← ints_mul,x.lag.right]
  first := by rw [← ints_mul,← ints_pow,x.lag.first]
  second := by rw [← ints_mul,← ints_pow,x.lag.last]

theorem shift (d : ℕ) : view A (ints A^d * X) = view A X := by
  ext Z
  unfold view
  simp only [Set.mem_ofPred_eq]
  apply forall_congr'
  intro x
  have h := (cast_mark x).reverse
  rw [Matrix.mul_assoc (ints A^d),← Matrix.mul_assoc (ints x.V),
    ← intertwine h,Matrix.mul_assoc,Matrix.mul_assoc,postpone]
  simp only [Matrix.mul_assoc]

theorem initial_test (r : Recurrent A) (h : Z ∈ view A X) : Lifts A A (X * Z) := by
  have t := h (initial r)
  change Lifts A A (ints (1 : Mat m m) * (X * Z) * ints (1 : Mat m m)) at t
  have e : ints (1 : Mat m m) = 1 := by simpa only [pow_zero] using ints_pow A 0
  simpa only [e,Matrix.one_mul,Matrix.mul_one] using t

theorem test_iff (s : Lag A A U V k) (t : Lag A A W Y l) :
    ints Y ∈ view A (ints U) ↔ ∀ x : Mark A, Same (pre s.flip x) (pre t.flip x) := by
  unfold view
  simp only [Set.mem_ofPred_eq]
  apply forall_congr'
  intro x
  change _ ↔ Realizes x.B x.B (x.V * U * (Y * x.U))
  rw [← natural_iff,ints_mul,ints_mul,ints_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,Matrix.mul_assoc]

theorem passes (s : Lag A A U V k) : ints V ∈ view A (ints U) :=
  (test_iff s s).mpr fun _ => Same.self _

end WilliamsSSE.Paper.SelfAction
end
