import Paper.AlgorithmInput
import Paper.StationaryFixed

/-! # Testing stationary invertibility without computing saturated bases -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegerAlgorithm
open Matrix Finset
open _root_.WilliamsSSE.Paper.PerronTest _root_.WilliamsSSE.Paper.Orbit
open _root_.WilliamsSSE.Paper.IntegralDet (tabulate tabulate_eq matrix matrix_eq)
open Williams.PositiveDelay (ints)
open WilliamsSSE.Paper.Pivot (Panel Z)
open WilliamsSSE.Paper.PosLag (frontBits lag numeratorBits)
variable {m n a b t r : ℕ} {δ : ℤ}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {R Y : Z m n} {W V : Z n m}
open WilliamsSSE.Paper.Stationary (Prescribed from_lag)

def inverseFor (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (Y : Z m n) :=
  let z := pivot Y
  let t := bitBound Y
  let P := zpow (ints B) n
  matrix (Williams.PositiveDelay.divideBy (matrix (P*z.1) *
    zpow (ints A) (PosLag.right m n t)) z.2)

def stationary (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (Y : Z m n) :=
  checkSigned A B Y (inverseFor A B Y) (lag m n (bitBound Y))

theorem stationary_iff (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (Y : Z m n) :
    stationary A B Y = true ↔ Prescribed A B Y := by
  rw [stationary,checkSigned_eq,PosLag.check_signed]
  refine ⟨from_lag,fun p => ?_⟩
  obtain ⟨V,k,v⟩ := p.lag
  have c := Pivot.chosen (bitBound_ok Y)
  have y : PosLag.PivotData Y (Pivot.selectedInverse Y).1 (Pivot.selectedInverse Y).2 (bitBound Y) :=
    ⟨c.1,c.2.1,c.2.2.1,c.2.2.2⟩
  simp only [inverseFor,matrix_eq,pivot_eq,zpow_eq]
  exact y.signed v

end WilliamsSSE.Paper.IntegerAlgorithm
