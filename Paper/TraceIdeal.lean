import SSE
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The regular trace kernel is the Jacobson radical
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.RegularTrace
open Module WilliamsSSE.Order
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]

/-- A pseudo-inverse for a stable power would otherwise give a
nonzero idempotent in the Jacobson radical. -/
theorem in_radical {x : D} (hx : x ∈ Ring.jacobson D) : IsNilpotent x := by
  let n := finrank ℚ D + 1
  obtain ⟨c,h⟩ := Order.stable x (n:=n) (Nat.le_succ _)
  have g : x^n*c ∈ (⊥ : Ideal D).jacobson := by
    rw [Ideal.jacobson_bot]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hx n (Nat.succ_pos _))
  obtain ⟨z,e⟩ := Ideal.mem_jacobson_iff.mp g (-1)
  rw [Ideal.mem_bot,sub_eq_zero,mul_neg_one,neg_mul] at e
  refine ⟨n,?_⟩
  calc
    x^n = 1*x^n := (one_mul _).symm
    _ = (-(z*(x^n*c))+z)*x^n := congrArg (· * x^n) e.symm
    _ = 0 := by rw [add_mul,neg_mul,mul_assoc z,h,neg_add_cancel]

theorem criterion {τ : D →ₗ[ℚ] ℚ} (t : Order.Trace τ) (x : D) :
    x ∈ Ring.jacobson D ↔ ∀ y, τ (x*y) = 0 := by
  constructor
  · exact fun h y => t.nil (in_radical (Ideal.mul_mem_right y _ h))
  intro h
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  have k : IsNilpotent (y*x) := by
    apply t.radical
    intro a
    rw [mul_assoc,t.cycle,mul_assoc,h]
  obtain ⟨u,hu⟩ := k.isUnit_one_add
  refine ⟨↑u⁻¹,?_⟩
  rw [Ideal.mem_bot,sub_eq_zero]
  calc
    _ = (↑u⁻¹ : D) * (1+y*x) := by rw [mul_add,mul_one,mul_assoc,add_comm]
    _ = 1 := by rw [← hu,Units.inv_mul]

theorem jacobson (x : D) :
    x ∈ Ring.jacobson D ↔ ∀ y, LinearMap.trace ℚ D (Algebra.lmul ℚ D (x*y)) = 0 :=
  criterion isTrace x

end WilliamsSSE.Paper.RegularTrace
end
