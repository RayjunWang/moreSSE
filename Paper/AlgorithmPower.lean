import Paper.DetAll
import Paper.IntegerScreen

/-! # Tabulated matrix powers on the fixed finite index set -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegerAlgorithm
open Matrix Finset
open _root_.WilliamsSSE.Paper.PerronTest _root_.WilliamsSSE.Paper.Orbit
open _root_.WilliamsSSE.Paper.IntegralDet (tabulate tabulate_eq matrix matrix_eq)
open Williams.PositiveDelay (ints)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {d k e m n t a b c h D : ℕ} {A : Matrix I I ℕ} {y : I → ℤ}

def via (A : Matrix I I ℤ) (k : ℕ) (e : I ≃ Fin (Fintype.card I)) :=
  let H := IntegralDet.powerTable (A.submatrix e.symm e.symm) k
  (IntegralDet.read H).submatrix e e

theorem via_eq (A : Matrix I I ℤ) (k : ℕ) (e : I ≃ Fin (Fintype.card I)) :
    via A k e = A^k := by
  change (IntegralDet.power (A.submatrix e.symm e.symm) k).submatrix e e = _
  rw [IntegralDet.power_eq]
  change (reindexRingEquiv ℤ e).symm ((reindexRingEquiv ℤ e A)^k) = _
  rw [map_pow,RingEquiv.symm_apply_apply]

def zpow (A : Matrix I I ℤ) (k : ℕ) :=
  Trunc.lift (via A k) (by intro e f; rw [via_eq,via_eq]) (Fintype.truncEquivFin I)

theorem zpow_eq (A : Matrix I I ℤ) (k : ℕ) : zpow A k = A^k := by
  rw [zpow,Trunc.eq (Fintype.truncEquivFin I) (Trunc.mk (Fintype.equivFin I)),
    Trunc.lift_mk,via_eq]

def powers (A : Matrix I I ℕ) (n : ℕ) := (zpow (ints A) n).map Int.toNat

theorem powers_eq (A : Matrix I I ℕ) (n : ℕ) : powers A n = A^n := by
  rw [powers,zpow_eq,← Williams.PositiveDelay.ints_pow]
  ext i j
  simp [ints]

def column (A : Matrix I I ℕ) (y : I → ℤ) (n : ℕ) :=
  tabulate (ints (powers A n) *ᵥ y)

theorem column_eq (A : Matrix I I ℕ) (y : I → ℤ) (n : ℕ) :
    column A y n = shifted A y n := by rw [column,tabulate_eq,powers_eq,shifted]

end WilliamsSSE.Paper.IntegerAlgorithm
