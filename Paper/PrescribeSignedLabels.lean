import Paper.PrescribeAdvance

/-! # Column maxima stabilize for arbitrary signed data -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay Williams.Components WilliamsSSE.Linear
variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}


def labelsAt (A : Matrix I I ℕ) (g : I → ℕ) (X : Matrix I J ℤ) (n : ℕ) :=
  advance g (absolute (ints A ^ n * X))

omit [Fintype J] [DecidableEq J] in
theorem label_decreases (a : Filtered g g A) (X : Matrix I J ℤ) (v : k ≤ n) :
    labelsAt A g X n ≤ labelsAt A g X k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le v
  have h := filtered_iff.mp (advancing g (absolute (ints A ^ k * X)))
  have t := filtered_iff.mpr (((allowed_ints a).pow s).mul h)
  intro j
  rw [labelsAt,Nat.add_comm,pow_add,Matrix.mul_assoc]
  exact advance_le fun i => t i j

omit [Fintype J] [DecidableEq J] in
theorem full_label (a : Filtered g g A) (X : Matrix I J ℤ) (n : ℕ) :
    labelsAt A g X (Fintype.card I) ≤ labelsAt A g X n := by
  have h := filtered_iff.mp (advancing g (absolute (ints A ^ n * X)))
  have t := filtered_iff.mpr (available a h)
  intro j
  exact advance_le fun i => t i j

omit [Fintype J] [DecidableEq J] in
theorem early_label (a : Filtered g g A) (X : Matrix I J ℤ) (s : ℕ) :
    advance g (absolute (ints A ^ Fintype.card I * X)) =
    advance g (absolute (ints A ^ (Fintype.card I + s) * X)) :=
  le_antisymm (full_label a X _) (label_decreases a X (Nat.le_add_right ..))

end WilliamsSSE.Paper.Prescription
end
