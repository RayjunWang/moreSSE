import Paper.TraceCoordinates

/-!
# The regular pairing detects the Jacobson radical in coordinates
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.RegularTrace
open Module WilliamsSSE.Order
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
variable {I : Type} [Fintype I] [DecidableEq I] (b : Basis I ℚ D)
theorem nullspace (x : D) :
    x ∈ Ring.jacobson D ↔ Matrix.vecMul (row b x) (gram b) = 0 := by
  rw [criterion isTrace]
  constructor
  · intro h
    exact funext (fun j => (regular_row b x j).trans (h _))
  intro h y
  have t (j : I) : Order.regular D (x*b j) = 0 := by
    rw [← regular_row b,h]
    rfl
  calc
    _ = Order.regular D (x*(∑ j, b.repr y j • b j)) := by rw [b.sum_repr]
    _ = 0 := by simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,t,smul_zero,Finset.sum_const_zero]

end WilliamsSSE.Paper.RegularTrace
end
