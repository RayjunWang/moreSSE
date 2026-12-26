import Paper.LagPolynomial

/-!
# Numerical bound for the lag exponent

Upper N x c d means that x is at most c times the d-th power of N+1.
Every step below is an inequality in natural numbers. The use of 1+N
keeps the estimates valid for inputs of size zero as well.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.ShortLag.Majorant

structure Upper (N x c d : ℕ) : Prop where
  le : x ≤ c * (N+1)^d

variable {N x y c d a b : ℕ}

theorem input (N : ℕ) : Upper N N 1 1 :=
  ⟨by rw [one_mul, pow_one]; exact Nat.le_succ _⟩

theorem constant (N k : ℕ) : Upper N k k 0 :=
  ⟨by rw [pow_zero, mul_one]⟩

theorem plus (u : Upper N x c d) (v : Upper N y a b) : Upper N (x+y) (c+a) (max d b) := by
  constructor
  rw [add_mul]
  exact Nat.add_le_add
    (u.le.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos N) (le_max_left d b))))
    (v.le.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (Nat.succ_pos N) (le_max_right d b))))

theorem times (u : Upper N x c d) (v : Upper N y a b) : Upper N (x*y) (c*a) (d+b) := by
  constructor
  rw [pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul u.le v.le

theorem predecessor (u : Upper N x c d) : Upper N (x-1) c d :=
  ⟨(Nat.sub_le _ _).trans u.le⟩

end WilliamsSSE.Paper.ShortLag.Majorant
