import Paper.AlgorithmOrbit
import Paper.AlgorithmPivot
import Paper.IntegerLag

/-! # A compiled test of a prescribed product up to delay -/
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

def checkSigned (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (Y : Z m n) (V : Z n m) (l : ℕ) :=
  decide (ints A*Y = Y*ints B ∧ ints B*V = V*ints A ∧
    Y*V = zpow (ints A) l ∧ V*Y = zpow (ints B) l)

theorem checkSigned_eq (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (Y : Z m n) (V : Z n m) (l : ℕ) :
    checkSigned A B Y V l = PosLag.checkSigned A B Y V l := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkSigned,PosLag.checkSigned,decide_eq_true_eq,zpow_eq]

def allColumns (A : Matrix (Fin m) (Fin m) ℕ) (Y : Z m n) (a t : ℕ) :=
  decide (∀ j, orbit A (Y.col j) a t = true)

theorem allColumns_eq (A : Matrix (Fin m) (Fin m) ℕ) (Y : Z m n) (a t : ℕ) :
    allColumns A Y a t = PosLag.checkColumns A Y a t := by
  apply Bool.eq_iff_iff.mpr
  simp only [allColumns,PosLag.checkColumns,decide_eq_true_eq,orbit_eq]

def delayed (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (R : Z m n) (a b r : ℕ) :=
  let t := frontBits n b r
  let P := zpow (ints B) n
  let Y := matrix (R * P)
  let z := pivot Y
  let V := matrix (Williams.PositiveDelay.divideBy (matrix (P*z.1) *
    zpow (ints A) (PosLag.right m n t)) z.2)
  checkSigned A B Y V (lag m n t) && (allColumns A Y a t &&
    allColumns B V b (numeratorBits m n t a b))

theorem delayed_eq (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (R : Z m n) (a b r : ℕ) : delayed A B R a b r = PosLag.lagTest A B R a b r := by
  simp only [delayed,PosLag.lagTest,checkSigned_eq,allColumns_eq,pivot_eq,zpow_eq,
    matrix_eq,PosLag.reverse,Williams.PositiveDelay.trimmed,Fintype.card_fin]

theorem delayed_iff (f : Pivot.Small a (ints A)) (g : Pivot.Small b (ints B)) (p : Pivot.Small r R) :
    delayed A B R a b r = true ↔ PosLag.Possible A B R := by
  rw [delayed_eq,PosLag.lag_test f g p]

end WilliamsSSE.Paper.IntegerAlgorithm
