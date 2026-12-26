import Paper.ThirdRest

/-! # An explicit uniform bound in arithmetic operations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods.Arithmetic
open Williams.PositiveDelay Williams.StationaryTriangles WilliamsSSE.Signed
open Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n : ℕ}

def charges (m n : ℕ) : ℕ :=
  m * (m * (n * 2)) + (m * (m * (m * (n * 9 + 1) + 1) + 1) +
  m * (n * (9*m + 26) + 1) + 1)

theorem charges_le (a : 0 < m) (b : 0 < n) : charges m n ≤ 51*m^3*n := by
  have t : 1 ≤ m^3*n := Nat.mul_pos (pow_pos a _) b
  have i : m ≤ m*n := Nat.le_mul_of_pos_right _ b
  have j : m^2 ≤ m^2*n := Nat.le_mul_of_pos_right _ b
  have k : m^3 ≤ m^3*n := Nat.le_mul_of_pos_right _ b
  have l : m*n ≤ m^2*n := Nat.mul_le_mul_right _ (by
    rw [pow_two]; exact Nat.le_mul_of_pos_right _ a)
  have r : m^2*n ≤ m^3*n := Nat.mul_le_mul_right _ (by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ a)
  unfold charges
  rw [show m * (m * (n * 2)) + (m * (m * (m * (n * 9 + 1) + 1) + 1) +
      m * (n * (9*m + 26) + 1) + 1) =
      9*(m^3*n) + 11*(m^2*n) + 26*(m*n) + m^3 + m^2 + 2*m + 1 by ring,
      mul_assoc 51]
  omega

end WilliamsSSE.Paper.LowPeriods.Arithmetic
end
