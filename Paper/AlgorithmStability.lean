import Paper.AlgorithmPower

/-! # Executable stability test by principal determinants -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegerAlgorithm
open Matrix Finset
open _root_.WilliamsSSE.Paper.PerronTest _root_.WilliamsSSE.Paper.Orbit
open _root_.WilliamsSSE.Paper.IntegralDet (tabulate tabulate_eq matrix matrix_eq)
open Williams.PositiveDelay (ints)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {d k e m n t a b c h D : ℕ} {A : Matrix I I ℕ} {y : I → ℤ}

def solve (v : ℤ) (P : PerronTest.Square k ℤ) : PerronTest.Square k ℤ :=
  let M := matrix (linear v P)
  matrix (IntegralDet.eval M • unpack (IntegralDet.solve M (rhs v k)))

theorem solve_eq (v : ℤ) (P : PerronTest.Square k ℤ) : solve v P = solution v P := by
  simp only [solve,matrix_eq,IntegralDet.eval_eq,IntegralDet.solve_eq,PerronTest.solution]

def lead (X : PerronTest.Square k ℤ) (n : ℕ) (g : n ≤ k) :=
  IntegralDet.eval (X.submatrix (Fin.castLE g) (Fin.castLE g))

theorem lead_eq (X : PerronTest.Square k ℤ) (n : ℕ) (g : n ≤ k) : lead X n g = leading X n g := by
  rw [lead,IntegralDet.eval_eq,PerronTest.leading]

def stable (d D h e m : ℕ) (v : ℤ) (V : PerronTest.Square k ℤ) :=
  nonzero h D (opDegree e k) (opCost d k m) (IntegralDet.eval (linear v V)) &&
    decide (∀ n : Fin (k+1), isPositive h D (solDegree e k*n.val) (leadCost d k m n.val)
      (lead (solve v V) n.val (Nat.le_of_lt_succ n.isLt)) = true)

theorem stable_eq (d D h e m : ℕ) (v : ℤ) (V : PerronTest.Square k ℤ) :
    stable d D h e m v V = stability d D h e m v V := by
  apply Bool.eq_iff_iff.mpr
  simp only [stable,stability,Bool.and_eq_true,decide_eq_true_eq,IntegralDet.eval_eq,lead_eq,solve_eq]

end WilliamsSSE.Paper.IntegerAlgorithm
