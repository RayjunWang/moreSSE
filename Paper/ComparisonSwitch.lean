import Paper.PrescribePrimitive

/-! # Interchanging two phase-preserving factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {I : Type} [Fintype I] [LinearOrder I] {A : Matrix I I ℕ}
  {q k m n p l : ℕ} {g : I → ℕ} {X Y Z U V W : Matrix I I ℤ}
  {B C : Matrix I I ℕ}

def Under (A : Matrix I I ℕ) (q : ℕ) (X : Matrix I I ℤ) :=
  ∀ i j, X i j≠0 → (A^q) i j≠0

structure Move (A : Matrix I I ℕ) (q : ℕ) (X : Matrix I I ℤ) : Prop where
  supp : Under A q X
  lag : ∃ Y k, PositiveDelay.Signed (ints A) (ints A) X Y (q*k) ∧ Under A q Y

def Switch (A : Matrix I I ℕ) (q : ℕ) (Z : Matrix I I ℤ) :=
  ∃ W X Y V l, Move A q W ∧ Move A q X ∧ Move A q Y ∧ Move A q V ∧
    W*Y*X*V=ints A^(q*l) ∧ W*X*Y*V=Z

theorem Move.comm (a : Move A q X) : ints A*X=X*ints A := by
  obtain ⟨_,_,h,_⟩ := a.lag
  exact h.forward

theorem Switch.comm (a : Switch A q Z) : ints A*Z=Z*ints A := by
  obtain ⟨_,_,_,_,_,h,i,j,u,_,rfl⟩ := a
  exact ((Commute.mul_right (show Commute _ _ from h.comm)
    i.comm).mul_right j.comm).mul_right u.comm

theorem Under.allowed (a : Under A q X) (h : Filtered g g A) : Allowed g g X := by
  intro i j e
  by_contra r
  exact e (h.pow q _ _ (a i j r))

theorem Under.names (a : Under A q (ints B)) (h : Filtered g g A) :
    Filtered g g B := by
  intro i j c
  apply h.pow q
  exact a i j (Int.natCast_ne_zero.mpr c)

theorem Under.aligned (a : Under A q (ints B)) (h : Aligned g g A) :
    Aligned g g B := by
  intro i j c
  apply h.pow q
  exact a i j (Int.natCast_ne_zero.mpr c)

end WilliamsSSE.Paper.Comparison
end
