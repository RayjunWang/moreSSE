import Paper.AlgorithmLag

/-! # Unconditional correctness with sizes obtained directly from the input -/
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

def bitBound (Y : Z m n) :=
  univ.sup fun i => univ.sup fun j => Nat.log 2 (Y i j).natAbs + 1

theorem bitBound_ok (Y : Z m n) : Pivot.Small (bitBound Y) Y := by
  intro i j
  have p : Nat.log 2 (Y i j).natAbs + 1 ≤ bitBound Y :=
    le_trans (Finset.le_sup (f:=fun j => Nat.log 2 (Y i j).natAbs+1) (mem_univ j))
      (Finset.le_sup (f:=fun i => univ.sup fun j => Nat.log 2 (Y i j).natAbs+1) (mem_univ i))
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Y i j).natAbs).le.trans
    (Nat.pow_le_pow_right (by decide) p)

def lagPossible (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (R : Z m n) :=
  delayed A B R (bitBound (ints A)) (bitBound (ints B)) (bitBound R)

theorem lagPossible_iff (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (R : Z m n) :
    lagPossible A B R = true ↔ PosLag.Possible A B R :=
  delayed_iff (bitBound_ok _) (bitBound_ok _) (bitBound_ok _)

def orbitPossible (A : Matrix (Fin m) (Fin m) ℕ) (y : Fin m → ℤ) :=
  orbit A y (bitBound (ints A)) (bitBound (of fun i (_ : Fin 1) => y i))

theorem orbitPossible_iff (A : Matrix (Fin m) (Fin m) ℕ) (y : Fin m → ℤ) :
    orbitPossible A y = true ↔ ∃ t, 0 ≤ ints A ^ t *ᵥ y := by
  apply orbit_iff
  refine ⟨fun i j => ?_,fun i => bitBound_ok (of fun j (_ : Fin 1) => y j) i 0⟩
  simpa using bitBound_ok (ints A) i j

end WilliamsSSE.Paper.IntegerAlgorithm
