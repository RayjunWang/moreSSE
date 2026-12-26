import Paper.LagNumerical
import Paper.HeadDecision

/-! # Theorem 21.2 with the actual input length on the read-only tape -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag
open Williams Williams.Components Machine

/-- The length prefix and terminal bit cover the additive one in the polynomial. -/
theorem binary_bound (A B : Square) :
    let N := (Bit.Tapes.stream (Binary.code (A,B))).length
    polynomial (size A + size B) ≤ 2^64 * N^34 := by
  change polynomial (size A + size B) ≤ 2^64 * (Bit.Tapes.stream (Binary.code (A,B))).length^34
  rw [Bit.Tapes.input_size]
  exact (numerical_bound _).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Bit.input_length (A,B)).1 34))

theorem binary_lag (A B : Square) :
    let N := (Bit.Tapes.stream (Binary.code (A,B))).length
    (ShiftEquivalent A B → ∃ d, 0 < d ∧ d ≤ 2^(2^64 * N^34) ∧ AtLag A B d) ∧
    (SSE A B → ∃ d X Y, 0 < d ∧ d ≤ 2^(2^64 * N^34) ∧ Lag A.2 B.2 X Y d ∧
      ∃ a, Action.Word A.2 B.2 (X*B.2^a)) :=
  (explicit (A:=A) (B:=B) le_rfl).mono (binary_bound A B)

end WilliamsSSE.Paper.ShortLag
