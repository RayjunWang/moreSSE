import Paper.LagEnvelopeTotal

/-! # A single monomial for both lag assertions of Theorem 21.2 -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag

/-- Including both transient-deletion steps and the bound from the finite action. -/
theorem coefficient_bound (N : ℕ) :
    polynomial N ≤ 10030921056644911421 * (N+1)^34 :=
  (Majorant.shortLag_polynomial (Majorant.input N)).le

theorem numerical_bound (N : ℕ) : polynomial N ≤ 2^64 * (N+1)^34 :=
  (coefficient_bound N).trans (Nat.mul_le_mul_right _
    (by decide : (10030921056644911421 : ℕ) ≤ 2^64))

/-- This is a shift-equivalence lag bound. In the strong case the forward
map is realized up to delay. No length bound on a realizing word is asserted. -/
theorem numerical {A B : Square} {N : ℕ} (a : size A + size B ≤ N) :
    Both A B (2^64 * (N+1)^34) :=
  (explicit a).mono (numerical_bound N)

theorem numerical_limit (A B : Square) :
    2^(polynomial (size A+size B)) ≤ 2^(2^64 * (size A+size B+1)^34) :=
  Nat.pow_le_pow_right (by decide) (numerical_bound _)

end WilliamsSSE.Paper.ShortLag
