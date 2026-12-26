import Paper.SignedLag
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The invertible restriction of a rational square matrix
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix Module
open WilliamsSSE.Signed (Mat)
open scoped TensorProduct
variable {m n k : ℕ} {A : Mat m m} {B : Mat n n}

abbrev RationalColumn (m : ℕ) := Fin m → ℚ

def rationalClock (A : Mat m m) : Module.End ℚ (RationalColumn m) :=
  Matrix.toLin' (Spectrum.rat A)

def stableRange (A : Mat m m) : Submodule ℚ (RationalColumn m) :=
  LinearMap.range (rationalClock A ^ m)

theorem stable_at (A : Mat m m) (j : ℕ) :
    LinearMap.ker (rationalClock A ^ j) ≤ LinearMap.ker (rationalClock A ^ m) := by
  simpa only [RationalColumn,Module.finrank_pi,Fintype.card_fin] using
    Module.End.ker_pow_le_ker_pow_finrank (rationalClock A) j

def projectStable (A : Mat m m) : RationalColumn m →ₗ[ℚ] stableRange A :=
  (rationalClock A ^ m).rangeRestrict

theorem project_val (A : Mat m m) (v : RationalColumn m) :
    (projectStable A v).val = (rationalClock A ^ m) v := rfl

theorem clock_comm (A : Mat m m) (v : RationalColumn m) :
    rationalClock A ((rationalClock A ^ m) v) = (rationalClock A ^ m) (rationalClock A v) := by
  rw [← Module.End.mul_apply,← pow_succ',pow_succ,Module.End.mul_apply]

def restrictClock (A : Mat m m) : Module.End ℚ (stableRange A) :=
  (rationalClock A).restrict (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(clock_comm A x).symm⟩)

theorem restrict_inj (A : Mat m m) : Function.Injective (restrictClock A) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨_,v,rfl⟩ e
  have h : rationalClock A ((rationalClock A ^ m) v) = 0 := congrArg Subtype.val e
  rw [← Module.End.mul_apply,← pow_succ'] at h
  exact Subtype.ext (stable_at A (m+1) h)

def stableClock (A : Mat m m) : stableRange A ≃ₗ[ℚ] stableRange A :=
  LinearEquiv.ofBijective (restrictClock A)
    ⟨restrict_inj A,LinearMap.injective_iff_surjective.mp (restrict_inj A)⟩

theorem clock_project (A : Mat m m) (x : RationalColumn m) :
    stableClock A (projectStable A x) = projectStable A (rationalClock A x) :=
  Subtype.ext (clock_comm A x)

end WilliamsSSE.Paper.Stationary
end
