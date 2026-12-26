import Paper.AlgorithmRoot

/-! # Normalization and Cramer numerators in the compiled routine -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegerAlgorithm
open Matrix Finset
open _root_.WilliamsSSE.Paper.PerronTest _root_.WilliamsSSE.Paper.Orbit
open _root_.WilliamsSSE.Paper.IntegralDet (tabulate tabulate_eq matrix matrix_eq)
open Williams.PositiveDelay (ints)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {d k e m n t a b c h D : ℕ} {A : Matrix I I ℕ} {y : I → ℤ}

def row (A : Matrix I I ℕ) (u : ℤ) (h : ℕ) :=
  let P := matrix (sample A u h)
  let δ := IntegralDet.eval P
  tabulate fun j => δ * IntegralDet.eval (P.updateCol j (fun _ => h))

theorem row_eq (A : Matrix I I ℕ) (u : ℤ) (h : ℕ) : row A u h = weighted A u h := by
  funext i
  simp only [row,matrix_eq,tabulate_eq,IntegralDet.eval_eq,weighted]

def sign (A : Matrix I I ℕ) (y : I → ℤ) (a b : ℕ) : Bool :=
  let d := Fintype.card I
  let k := comparisons d a b
  let D := radius d (2^a)
  let h := 2^k
  isPositive h D (2*d) (dotHeight d D (2^a) (2^b)) (row A (root A D k) h ⬝ᵥ y)

theorem sign_eq (A : Matrix I I ℕ) (y : I → ℤ) (a b : ℕ) : sign A y a b = dotTest A y a b := by
  simp only [sign,root_eq,row_eq,dotTest]

def scale (A : Matrix I I ℕ) (h : ℕ) (u : ℤ) (L : ℕ) :=
  u^L * IntegralDet.eval (sample A u h)^2

theorem scale_eq (A : Matrix I I ℕ) (h : ℕ) (u : ℤ) (L : ℕ) :
    scale A h u L = scaleInt A h u L := by rw [scale,IntegralDet.eval_eq,scaleInt]

def values (A : Matrix I I ℕ) (h : ℕ) (u : ℤ) (B : Matrix J J ℕ) (z : J → ℤ)
    (ι : I → J) (L : ℕ) : ℕ → ℤ :=
  let w := row A u h
  fun n => u^(L-n) * (w ⬝ᵥ (column B z n ∘ ι)) * h^n

theorem values_eq (A : Matrix I I ℕ) (h : ℕ) (u : ℤ) (B : Matrix J J ℕ) (z : J → ℤ)
    (ι : I → J) (L : ℕ) : values A h u B z ι L = scalarData A h u B z ι L := by
  funext n
  simp only [values,scalarData,row_eq,column_eq]

end WilliamsSSE.Paper.IntegerAlgorithm
