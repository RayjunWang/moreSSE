import Paper.TraceIdeal

/-!
# The left inverse criterion and a trace test for a nonzero idempotent
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.RegularTrace
open Module WilliamsSSE.Order
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]

omit [FiniteDimensional ℚ D] [Algebra ℚ D] in
theorem left_inverse (x : D) :
    x ∈ Ring.jacobson D ↔ ∀ y : D, ∃ z : D, z*(1+y*x) = 1 := by
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  simp only [Ideal.mem_bot,sub_eq_zero,mul_add,mul_one,mul_assoc,add_comm]

theorem stable_idempotent (x : D) :
    let n := finrank ℚ D + 1
    ∃ c, x^n*c*x^n = x^n ∧ IsIdempotentElem (x^n*c) ∧
      ((x^n = 0) ↔ Order.regular D (x^n*c) = 0) := by
  obtain ⟨c,h⟩ := Order.stable x (Nat.le_succ _)
  let n := finrank ℚ D + 1
  have e : x^n*c*(x^n*c) = x^n*c := by rw [← mul_assoc,h]
  refine ⟨c,h,e,?_⟩
  constructor
  · intro g
    simp only [g,zero_mul,map_zero]
  intro k
  have a := Order.isTrace.proj e k
  rw [a,zero_mul] at h
  exact h.symm

end WilliamsSSE.Paper.RegularTrace
end
