import Paper.LocalSolver

/-! # Unit generator output in the supplied coordinates -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.OrderLocalization
open Matrix

def values {s n : ℕ} (w : Option (Fin s) → ℤ) (d r : ℕ)
    (X : Forms.Tuple (Option (Fin s)) n) (c : Fin n → ℚ) : List (Fin n → ℚ) :=
  (Local.generateAut w d r X).map fun P => P *ᵥ c

end WilliamsSSE.Paper.OrderLocalization
