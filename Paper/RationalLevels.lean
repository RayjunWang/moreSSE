import Paper.RationalStable

/-!
# Rational images of the integer levels
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix Module
open WilliamsSSE.Signed (Mat)
open scoped TensorProduct
variable {m n k : ℕ} {A : Mat m m} {B : Mat n n}

def rationalVector (m : ℕ) : Column m →ₗ[ℤ] RationalColumn m where
  toFun v := fun i => (v i : ℚ)
  map_add' v w := by ext i; simp
  map_smul' z v := by ext i; simp

theorem vector_inj (m : ℕ) : Function.Injective (rationalVector m) := by
  intro x y e
  funext i
  exact Int.cast_injective (α := ℚ) (congrFun e i)

theorem clock_cast (A : Mat m m) (v : Column m) :
    rationalClock A (rationalVector m v) = rationalVector m (ints A *ᵥ v) := by
  funext i
  simp [rationalClock,rationalVector,Matrix.mulVec,dotProduct,ints]

theorem clock_power (A : Mat m m) (v : Column m) (j : ℕ) :
    (rationalClock A ^ j) (rationalVector m v) = rationalVector m (ints (A^j) *ᵥ v) := by
  induction j with
  | zero => simp [ints]
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,ih,clock_cast,Matrix.mulVec_mulVec,
      ← ints_mul,← pow_succ']

def slideBack (A : Mat m m) (i : ℕ) : stableRange A ≃ₗ[ℚ] stableRange A :=
  (stableClock A).symm ^ i

theorem slideBack_zero (A : Mat m m) (v : stableRange A) :
    slideBack A 0 v = v := by rw [slideBack,pow_zero]; rfl

theorem slideBack_next (A : Mat m m) (i : ℕ) (v : stableRange A) :
    slideBack A (i+1) v = (stableClock A).symm (slideBack A i v) := by
  rw [slideBack,pow_succ']
  rfl

theorem slideBack_cancel (A : Mat m m) (i : ℕ) (v : stableRange A) :
    slideBack A (i+1) (stableClock A v) = slideBack A i v := by
  rw [slideBack,pow_succ]
  change ((stableClock A).symm ^ i) ((stableClock A).symm (stableClock A v)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end WilliamsSSE.Paper.Stationary
end
