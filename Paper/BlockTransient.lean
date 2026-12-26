import SSE
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Removing a block of transient states in one elementary step
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.BlockCuts
open Matrix Williams.Components Williams.Action
variable {I J L : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

variable (C : Matrix I I ℕ) (a : Matrix I L ℕ) (b : Matrix L J ℕ)
  (X : Matrix I J ℕ) (D : Matrix J J ℕ)

/-- The three blocks are indexed by I, L and J. No internal edges
are allowed in the middle block. The other two blocks may be empty. -/
def transient := tri C (fromCols a X) (tri (0 : Matrix L L ℕ) b D)

def forward (b : Matrix L J ℕ) (X : Matrix I J ℕ) (D : Matrix J J ℕ) :=
  tri (1 : Matrix I I ℕ) X (fromRows b D)

def reverse (C : Matrix I I ℕ) (a : Matrix I L ℕ) (J : Type) [DecidableEq J] :=
  tri C (fromCols a (0 : Matrix I J ℕ)) (fromCols (0 : Matrix J L ℕ) (1 : Matrix J J ℕ))

theorem first : forward b X D * reverse C a J = transient C a b X D := by
  have w : fromCols a 0 + fromCols 0 X = fromCols a X := by
    ext i j
    cases j <;> simp
  rw [forward,reverse,transient,tri_mul,Matrix.one_mul,Matrix.one_mul,
    mul_fromCols,Matrix.mul_zero,Matrix.mul_one,w,fromRows_mul_fromCols,
    Matrix.mul_zero,Matrix.mul_zero,Matrix.mul_one,Matrix.mul_one]
  rfl

variable [Fintype L]

theorem second :
    reverse C a J * forward b X D = tri C (C*X+a*b) D := by
  rw [forward,reverse,tri_mul,Matrix.mul_one,fromCols_mul_fromRows,
    fromCols_mul_fromRows,Matrix.zero_mul,Matrix.one_mul,Matrix.zero_mul,add_zero,zero_add]

theorem remove :
    Williams.Action.Word (transient C a b X D) (tri C (C*X+a*b) D) (forward b X D) :=
  Williams.Action.Word.step _ _ (first C a b X D) (second C a b X D)

end WilliamsSSE.Paper.BlockCuts
end
