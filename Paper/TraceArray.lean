import Paper.TraceDiscard
import Paper.FormsGenerators

/-!
# The exact test on integral structure constants
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.RegularTrace
open Module WilliamsSSE.Order
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]

variable {s : ℕ}
abbrev Block (s : ℕ) := Matrix (Fin s) (Fin s) ℚ

def test (T : Fin s → Block s) (v : Fin s → ℚ) : Bool :=
  decide (∀ j, ∑ i, v i * Matrix.trace (T i * T j) = 0)

theorem test_iff (b : Basis (Fin s) ℚ D) (x : D) :
    test (fun i => mult b (b i)) (row b x) = true ↔ x ∈ Ring.jacobson D := by
  rw [test,decide_eq_true_eq,nullspace b,funext_iff]
  rfl

def cast (T : Forms.Tuple (Option (Fin s)) s) (i : Fin s) : Block s :=
  Matrix.of fun j k => (T (some i) j k : ℚ)

open Forms.IntegralAction

omit [FiniteDimensional ℚ D] in
theorem table_eq {Λ : Subring D} {b : Basis (Fin s) ℚ D}
    (h : Forms.Integral Λ.toAddSubgroup b) :
    cast (structureTable b) = fun i => mult b (b i) := by
  funext i
  ext j k
  exact (table_spec h i k j).symm

theorem effective {Λ : Subring D} {b : Basis (Fin s) ℚ D}
    (h : Forms.Integral Λ.toAddSubgroup b) (x : D) :
    test (cast (structureTable b)) (row b x) = true ↔ StableOrder.reduced D x = 0 := by
  rw [table_eq h,test_iff,quotient_map]

end WilliamsSSE.Paper.RegularTrace
