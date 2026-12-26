import Paper.QuotientRadical
import Paper.TracePowers
import Paper.TraceNullspace

/-!
# Identifying the actual quotient used by the bounded algorithm
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.RegularTrace
open Module WilliamsSSE.Order
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]

open StableOrder

theorem discard_eq (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] :
    discard D = Ring.jacobson D := by
  ext x
  rw [criterion isTrace]
  change (∀ y, Order.regular D (1*x*y) = 0) ↔ _
  simp only [one_mul]

theorem quotient_map (x : D) : reduced D x = 0 ↔ x ∈ Ring.jacobson D := by
  rw [← discard_eq]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem quotient_equations {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I ℚ D) (x : D) :
    reduced D x = 0 ↔ Matrix.vecMul (row b x) (gram b) = 0 :=
  (quotient_map _).trans (nullspace b x)

theorem bounded_nil (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] :
    (discard D) ^ finrank ℚ D = ⊥ := by
  rw [discard_eq,power]

theorem quotient_ring (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] :
    IsSemisimpleRing (D ⧸ discard D) := by
  have h : Order.Reduction (reduced D) 1 (Order.regular D) :=
    Order.quotient Order.isTrace (fun _ => Commute.one_left _)
  exact reduction_semisimple h

end WilliamsSSE.Paper.RegularTrace
end
