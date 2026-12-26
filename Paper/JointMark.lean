import Paper.JointPrepare

/-! # Recurrent partners with a specified nonnegative equivalence -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

structure Mark (A : Matrix I I ℕ) where
  target : Type
  [ft : Fintype target]
  [eq : DecidableEq target]
  B : Matrix target target ℕ
  live : Recurrent B
  U : Matrix I target ℕ
  V : Matrix target I ℕ
  n : ℕ
  lag : Lag A B U V n

attribute [instance] Mark.ft Mark.eq

def tagged (r : Recurrent B) (s : Lag A B U V n) : Mark A :=
  {target := J, B := B, live := r, U := U, V := V, n := n, lag := s}

def Same (x y : Mark A) := Realizes x.B y.B (x.V * y.U)

theorem Same.self (x : Mark A) : Same x x := by
  rw [Same,x.lag.last]
  exact word (Word.delay _ _)

theorem Same.symm {x y : Mark A} (h : Same x y) : Same y x :=
  opposite (compose x.lag.flip y.lag) h

theorem Same.trans {x y z : Mark A} (s : Same x y) (t : Same y z) : Same x z := by
  have w := product (compose x.lag.flip y.lag).left s t
  rw [Matrix.mul_assoc,← Matrix.mul_assoc y.U,y.lag.first,
    ← Matrix.mul_assoc,← Components.commute x.lag.right,Matrix.mul_assoc] at w
  exact (undelay _).mp w

def pre (s : Lag A B U V n) (x : Mark B) : Mark A :=
  tagged x.live (compose s x.lag)

theorem same_pre (s : Lag A B U V n) (x y : Mark B) :
    Same (pre s x) (pre s y) ↔ Same x y := by
  change Realizes x.B y.B (x.V*V*(U*y.U)) ↔ _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc V,s.last,
    ← Matrix.mul_assoc,← Components.commute x.lag.right,Matrix.mul_assoc]
  exact undelay _

theorem pre_back (s : Lag A B U V n) (x : Mark A) : Same (pre s (pre s.flip x)) x := by
  change Realizes x.B x.B (x.V*U*V*x.U)
  rw [Matrix.mul_assoc x.V U,s.first,← Components.commute x.lag.right,
    Matrix.mul_assoc,x.lag.last,← pow_add]
  exact word (Word.delay _ _)

structure Classifier (A : Matrix I I ℕ) (E : Type) where
  pay : Mark A → E
  test : ∀ x y, Same x y ↔ pay x = pay y
  onto : Function.Surjective pay

def Classifier.transport (q : Classifier B E) (p : Lag A B U V n) : Classifier A E where
  pay x := q.pay (pre p.flip x)
  test x y := (same_pre p.flip x y).symm.trans (q.test _ _)
  onto e := by
    obtain ⟨x,rfl⟩ := q.onto e
    exact ⟨pre p x,(q.test _ _).mp (pre_back p.flip x)⟩

def Classifier.rename (q : Classifier A E) (f : E ≃ F) : Classifier A F where
  pay x := f (q.pay x)
  test x y := (q.test x y).trans f.injective.eq_iff.symm
  onto := f.surjective.comp q.onto

end WilliamsSSE.Paper.Joint
end
