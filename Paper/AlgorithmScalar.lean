import Paper.AlgorithmWeight
import Paper.AlgorithmTables

/-! # Assembling the finite test for a selected orbit of columns -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegerAlgorithm
open Matrix Finset
open _root_.WilliamsSSE.Paper.PerronTest _root_.WilliamsSSE.Paper.Orbit
open _root_.WilliamsSSE.Paper.IntegralDet (tabulate tabulate_eq matrix matrix_eq)
open Williams.PositiveDelay (ints)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {d k e m n t a b c h D : ℕ} {A : Matrix I I ℕ} {y : I → ℤ}

def computeScalar (A : Matrix I I ℕ) (B : Matrix J J ℕ) (z : J → ℤ) (ι : I → J) (a b c : ℕ) :=
  let d := Fintype.card I
  let N := Fintype.card J
  let D := radius d (2^c)
  let k := steps d N a b c
  let u := root A D k
  assess d D (2^k) N (2*N+2*d) (sampleSize d N a b c) (scale A (2^k) u (2*N))
    (values A (2^k) u B z ι (2*N))

theorem compute_eq (A : Matrix I I ℕ) (B : Matrix J J ℕ) (z : J → ℤ)
    (ι : I → J) (a b c : ℕ) : computeScalar A B z ι a b c = scalarTest A B z ι a b c := by
  simp only [computeScalar,root_eq,assess_eq,scale_eq,values_eq,scalarTest]

def allZero (B : Matrix J J ℕ) (z : J → ℤ) (ι : I → J) : Bool :=
  decide (∀ t : Fin (Fintype.card J), ∀ i, column B z (Fintype.card J+t.val) (ι i) = 0)

omit [DecidableEq I] in
theorem allZero_eq (B : Matrix J J ℕ) (z : J → ℤ) (ι : I → J) :
    allZero B z ι = zeroTest B z ι := by simp only [allZero,zeroTest,column_eq]

def phase (A : Matrix I I ℕ) (B : Matrix J J ℕ) (z : J → ℤ) (ι : I → J) (a b c : ℕ) :=
  allZero B z ι || computeScalar A B z ι a b c

theorem phase_eq (A : Matrix I I ℕ) (B : Matrix J J ℕ) (z : J → ℤ) (ι : I → J)
    (a b c : ℕ) : phase A B z ι a b c = phaseTest A B z ι a b c := by
  rw [phase,allZero_eq,compute_eq,phaseTest]

end WilliamsSSE.Paper.IntegerAlgorithm
