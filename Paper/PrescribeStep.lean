import Paper.PrescribeComponents

/-! # Transport through one elementary equivalence at either end -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}

variable [Fintype K] [LinearOrder K]

theorem source {R : Matrix I K ℕ} {S : Matrix K I ℕ}
    (w : Admissible A B X) (e : R * S = A) :
    Admissible (S*R) B (ints S*X) ∧ (Lifts (S*R) B (ints S*X) ↔ Lifts A B X) := by
  obtain ⟨k,U,V,l,r,t⟩ := w.witness
  have s : ints (S*R) * ints S = ints S * ints A := by rw [← ints_mul,← ints_mul,Matrix.mul_assoc,e]
  have f : ints (S*U) = ints (S*R)^k * (ints S*X) := by
    rw [ints_mul,t,← Matrix.mul_assoc,← intertwine s,Matrix.mul_assoc]
  refine ⟨⟨?_,k,_,_,_,lag_step r e,f⟩,(lift_iff f).trans ((source_step e).trans (lift_iff t).symm)⟩
  rw [← Matrix.mul_assoc,s,Matrix.mul_assoc,w.intertwines,Matrix.mul_assoc]

theorem target {R : Matrix J K ℕ} {S : Matrix K J ℕ}
    (w : Admissible A B X) (e : R * S = B) :
    Admissible A (S*R) (X*ints R) ∧ (Lifts A (S*R) (X*ints R) ↔ Lifts A B X) := by
  obtain ⟨k,U,V,l,r,t⟩ := w.witness
  have f : ints (U*R) = ints A^k * (X*ints R) := by rw [ints_mul,t,Matrix.mul_assoc]
  refine ⟨⟨?_,k,_,_,_,(lag_step r.flip e).flip,f⟩,
    (lift_iff f).trans ((target_step r e).trans (lift_iff t).symm)⟩
  rw [← Matrix.mul_assoc,w.intertwines,Matrix.mul_assoc,Matrix.mul_assoc X (ints R),
    ← ints_mul,← ints_mul,← Matrix.mul_assoc,e]

end WilliamsSSE.Paper.Prescription
