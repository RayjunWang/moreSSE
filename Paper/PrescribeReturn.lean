import Paper.PrescribeLag

/-! # Comparison along one fixed return, while retaining the one-step product -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}

theorem Admissible.multiple (w : Admissible A B X) (hp : 0 < p) :
    ∃ k U V l, Lag A B U V l ∧ ints U = ints (A^p)^k * early (A^p) X := by
  obtain ⟨k,U,V,l,r,e⟩ := (w.later (p * Fintype.card I)).witness
  refine ⟨k,_,_,_,(r.flip.delay ((p-1)*k)).flip,?_⟩
  rw [early,ints_mul,ints_pow,e,ints_pow,← Matrix.mul_assoc,← pow_add,← pow_mul,← pow_mul,
    ← Nat.succ_mul,show (p-1).succ=p by omega]

omit [DecidableEq J] in
theorem late_iff (e : ints U = ints (A^p)^k * early (A^p) X) :
    Lifts A B X ↔ Realizes A B U := by
  rw [early,ints_pow,← Matrix.mul_assoc,← pow_add,← pow_mul] at e
  exact lift_iff e

theorem Admissible.diagonal (w : Admissible A B X) (a : Filtered g g A)
    (r : Lag A B U V l) (e : ints U = ints A^k * early A X) (i : ℕ) :
    Admissible (block g i i A) (block (advance g U) i i B)
      (part g (advance g U) i (early A X)) ∧
      (Lifts (block g i i A) (block (advance g U) i i B) (part g (advance g U) i (early A X)) ↔
        Realizes (block g i i A) (block (advance g U) i i B) (matched g (advance g U) i U)) := by
  have z := transfer_ok (A:=A) (g:=g) (X:=X)
  rw [transfer_eq a e] at z
  have rwx : Admissible A B (early A X) := w.later _
  exact ⟨rwx.corner a (r.order a).1 z i r (r.order a).2 e,lift_iff (Prescription.diagonal a z e i)⟩

end WilliamsSSE.Paper.Prescription
