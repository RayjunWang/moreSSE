import Paper.OrbitData
import Paper.PerronWeight

/-! # Complexification of the real orbit and its phase projection -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}

def iterateColumn (A : Matrix I I ℕ) (y : I → ℤ) (n : ℕ) :=
  realM A ^ n *ᵥ fun i => (y i:ℝ)

def phaseAt (A : Matrix I I ℕ) (y : I → ℤ) (ι : J → I) (n : ℕ) := iterateColumn A y n ∘ ι

def scalarSeq (A : Matrix I I ℕ) (y : I → ℤ) (ι : J → I) (w : J → ℝ) (r : ℝ) (n : ℕ) :=
  (r⁻¹)^n * (w ⬝ᵥ phaseAt A y ι n)

def row (ι : J → I) (w : J → ℝ) (i : I) : ℂ := ∑ j, if ι j = i then (w j:ℂ) else 0
def line (x : J → ℝ) (j : J) := (x j : ℂ)
def arg (y : I → ℤ) (i : I) := (y i : ℂ)

theorem lifted (A : Matrix I I ℕ) (k : ℕ) (i j : I) :
    ((liftInt (ints A))^k) i j = ((realM A ^ k) i j : ℂ) := by
  rw [realM_pow,liftInt,← Matrix.map_pow,← Williams.PositiveDelay.ints_pow]
  change (((A^k) i j : ℤ) : ℂ) = (((A^k) i j : ℝ) : ℂ)
  simp

theorem lifted_vector (A : Matrix I I ℕ) (y : I → ℤ) (k : ℕ) (i : I) :
    ((liftInt (ints A))^k *ᵥ arg y) i = (iterateColumn A y k i : ℂ) := by
  simp only [mulVec,dotProduct,arg,lifted,iterateColumn,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_intCast]

omit [DecidableEq J] in
theorem row_dot (ι : J → I) (w : J → ℝ) (u : I → ℂ) :
    row ι w ⬝ᵥ u = ∑ j, (w j : ℂ)*u (ι j) := by
  unfold row dotProduct
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [ite_mul]

omit [DecidableEq J] in
theorem conversion (A : Matrix I I ℕ) (y : I → ℤ) (ι : J → I) (w : J → ℝ) (r : ℝ) :
    complexify (scalarSeq A y ι w r) = observed r (liftInt (ints A)) (row ι w) (arg y) := by
  funext i
  rw [complexify,scalarSeq,observed,row_dot]
  simp only [dotProduct,phaseAt,Function.comp_apply,lifted_vector,Complex.ofReal_mul,
    Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_inv]

end WilliamsSSE.Paper.Orbit
end
