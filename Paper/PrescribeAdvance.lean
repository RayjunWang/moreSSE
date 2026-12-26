import Paper.PrescribeSupport

/-! # Reading matched blocks from the early signed product -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay Williams.Components WilliamsSSE.Linear
variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}

def early (A : Matrix I I ℕ) (X : Matrix I J ℤ) := ints A ^ Fintype.card I * X

def transfer (A : Matrix I I ℕ) (g : I → ℕ) (X : Matrix I J ℤ) :=
  advance g (absolute (early A X))

omit [Fintype J] [DecidableEq J] in
theorem transfer_ok : Allowed g (transfer A g X) (early A X) :=
  filtered_iff.mp (advancing _ _)

omit [Fintype J] [DecidableEq J] in
theorem transfer_eq (a : Filtered g g A) (e : ints U = ints A^k * early A X) :
    transfer A g X = advance g U := by
  have u := allowed_ints (advancing g U)
  rw [e,early,← Matrix.mul_assoc,← pow_add] at u
  have v := filtered_iff.mpr (available a u)
  have t := filtered_iff.mpr (((allowed_ints a).pow k).mul (transfer_ok (A:=A) (X:=X) (g:=g)))
  rw [← e,absolute_ints] at t
  funext j
  exact le_antisymm (advance_le fun i => v i j) (advance_le fun i => t i j)

omit [Fintype J] [DecidableEq J] in
theorem diagonal (a : Filtered g g A) (z : Allowed g h X) (e : ints U = ints A^k * X) (i : ℕ) :
    ints (matched g h i U) = ints (block g i i A)^k * part g h i X := by
  change part g h i (ints U) = _
  rw [e,part_mul i ((allowed_ints a).pow k) z,part_pow i (allowed_ints a)]
  rfl

end WilliamsSSE.Paper.Prescription
