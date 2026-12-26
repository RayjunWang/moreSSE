import Paper.TraceIdeal

/-!
# The finite trace matrix of a multiplication table
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.RegularTrace
open Module WilliamsSSE.Order
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
variable {I : Type} [Fintype I] [DecidableEq I] (b : Basis I ℚ D)
def row (x : D) : I → ℚ := fun i => b.repr x i

def mult (x : D) : Matrix I I ℚ := Matrix.of fun i j => b.repr (x*b j) i

def gram : Matrix I I ℚ := Matrix.of fun i j => Matrix.trace (mult b (b i) * mult b (b j))

omit [FiniteDimensional ℚ D] in
theorem mult_eq (x : D) :
    mult b x = LinearMap.toMatrix b b (Algebra.lmul ℚ D x) := by
  ext i j
  simp [mult,LinearMap.toMatrix_apply]

omit [FiniteDimensional ℚ D] in
theorem trace_eq (x : D) : Matrix.trace (mult b x) = Order.regular D x := by
  rw [mult_eq,← LinearMap.trace_eq_matrix_trace]
  rfl

omit [FiniteDimensional ℚ D] in
theorem gram_apply (i j : I) : gram b i j = Order.regular D (b i*b j) := by
  change Matrix.trace (mult b (b i) * mult b (b j)) = _
  rw [← trace_eq b,mult_eq,mult_eq,mult_eq,map_mul,LinearMap.toMatrix_mul]

omit [FiniteDimensional ℚ D] in
theorem regular_row (x : D) (j : I) :
    Matrix.vecMul (row b x) (gram b) j = Order.regular D (x*b j) := by
  change (∑ i, b.repr x i * gram b i j) = _
  simp_rw [gram_apply]
  calc
    _ = Order.regular D ((∑ i, b.repr x i • b i)*b j) := by
      simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    _ = _ := by rw [b.sum_repr]

end WilliamsSSE.Paper.RegularTrace
end
