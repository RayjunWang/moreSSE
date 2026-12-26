import Paper.OrbitZero
import Paper.OrbitResidue

/-! # The last nonzero incoming label stabilizes by the matrix order -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay Williams.Components WilliamsSSE.Linear
variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}

def absolute (X : Matrix I J ℤ) := Matrix.of fun i j => (X i j).natAbs

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem filtered_iff : Filtered g h (absolute X) ↔ PositiveDelay.Allowed g h X := by
  simp only [Filtered,absolute,of_apply,ne_eq,Int.natAbs_eq_zero,PositiveDelay.Allowed]
  exact ⟨fun a i j z => Classical.byContradiction fun e => z (a i j e), fun a i j e => Classical.byContradiction fun z => e (a i j z)⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem absolute_ints (U : Matrix I J ℕ) : absolute (ints U) = U := by
  ext i j
  simp [absolute]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem allowed_ints (a : Filtered g h U) : Allowed g h (ints U) :=
  filtered_iff.mp (by rw [absolute_ints]; exact a)

omit [Fintype J] [DecidableEq J] in
theorem observation (A : Matrix I I ℕ) (X : Matrix I J ℤ) (i : I) (j : J) (n : ℕ) :
    (Orbit.iterateColumn A (X.col j) n i:ℂ) = ((ints A^n * X) i j:ℂ) := by
  rw [← Orbit.shifted_real,Complex.ofReal_intCast,Orbit.shifted,ints_pow]
  rfl

omit [Fintype J] [DecidableEq J] in
theorem available (a : Filtered g g A) (u : Allowed g h (ints A^k * X)) :
    Allowed g h (ints A^Fintype.card I * X) := by
  intro i j z
  obtain ⟨l,w,o⟩ := Orbit.column_killed A (X.col j) i
  have v : Orbit.Ends (fun n => (Orbit.iterateColumn A (X.col j) n i:ℂ)) := by
    refine ⟨k,fun n hn => ?_⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
    dsimp only
    rw [observation,add_comm,pow_add,Matrix.mul_assoc,((allowed_ints a).pow t |>.mul u) i j z]
    simp
  have q := o.zero_after v (Fintype.card I) w.le
  rw [observation] at q
  exact_mod_cast q

end WilliamsSSE.Paper.Prescription
