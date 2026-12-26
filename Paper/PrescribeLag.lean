import Paper.PrescribeAdvance

/-! # Delaying a signed intertwiner until it is part of an ordinary lag -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}

structure Admissible (A : Matrix I I ℕ) (B : Matrix J J ℕ) (X : Matrix I J ℤ) : Prop where
  intertwines : ints A * X = X * ints B
  witness : ∃ k U V l, Lag A B U V l ∧ ints U = ints A^k * X

theorem Admissible.later (w : Admissible A B X) (d : ℕ) : Admissible A B (ints A^d * X) := by
  constructor
  · rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,w.intertwines,Matrix.mul_assoc]
  obtain ⟨k,U,V,l,r,e⟩ := w.witness
  refine ⟨k,_,_,_,(r.flip.delay d).flip,?_⟩
  rw [ints_mul,ints_pow,e,← Matrix.mul_assoc,← pow_add,Nat.add_comm d k,pow_add,Matrix.mul_assoc]

omit [DecidableEq J] in
theorem lift_iff (e : ints U = ints A^k * X) : Lifts A B X ↔ Realizes A B U := by
  rw [← natural_iff,e,postpone]

theorem Admissible.corner (w : Admissible A B X) (a : Filtered g g A)
    (b : Filtered h h B) (z : Allowed g h X) (i : ℕ)
    (r : Lag A B U V l) (v : Filtered h g V) (e : ints U = ints A^k * X) :
    Admissible (block g i i A) (block h i i B) (part g h i X) := by
  have u := filtered_iff.mpr (((allowed_ints a).pow k).mul z)
  rw [← e,absolute_ints] at u
  refine ⟨?_,k,_,_,_,r.restrict a b u v i,diagonal a z e i⟩
  change part g g i (ints A) * _ = _ * part h h i (ints B)
  rw [← part_mul i (allowed_ints a) z,← part_mul i z (allowed_ints b),w.intertwines]

theorem Admissible.power (w : Admissible A B X) (hp : 0 < p) :
    Admissible (A^p) (B^p) X := by
  obtain ⟨k,U,V,l,r,e⟩ := w.witness
  refine ⟨?_,k,_,_,_,((r.flip.delay ((p-1)*k)).flip.raise hp),?_⟩
  · rw [ints_pow,ints_pow,intertwine w.intertwines]
  rw [ints_mul,ints_pow,e,ints_pow,← Matrix.mul_assoc,← pow_add,← pow_mul,
    ← Nat.succ_mul,show (p-1).succ=p by omega]

end WilliamsSSE.Paper.Prescription
