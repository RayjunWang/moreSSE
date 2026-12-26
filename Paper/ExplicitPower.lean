import Paper.StackDecision

/-! # A numerical running-time majorant uniform over all inputs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

def exponent (n : ℕ) := (n+2)^digits (n+2)

def polynomial (P : Polynomial ℕ) : Polynomial ℕ :=
  P + C 4 * X + C 4

def threshold (P : Polynomial ℕ) :=
  max ((polynomial P).eval 1) (2^(polynomial P).natDegree)

theorem evaluate (P : Polynomial ℕ) (n : ℕ) :
    (polynomial P).eval n = P.eval n + 4*n + 4 := by
  simp [polynomial]

theorem geometric (P : Polynomial ℕ) (n : ℕ) :
    P.eval n ≤ P.eval 1 * (n+2)^P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i h
  have k : i ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  rw [one_pow,mul_one]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_add_right n 2) i).trans
    (Nat.pow_le_pow_right (by omega) k))

theorem majorant (h : threshold P ≤ n) : (polynomial P).eval n ≤ exponent n := by
  have v := max_le_iff.mp h
  have g : (polynomial P).natDegree ≤ Nat.log 2 (n+2) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (v.2.trans (by omega))
  unfold exponent digits
  rw [pow_succ']
  exact (geometric (polynomial P) n).trans
    (Nat.mul_le_mul (v.1.trans (by omega)) (Nat.pow_le_pow_right (by omega) g))

theorem lower (n : ℕ) : 3*n+2 ≤ exponent n := by
  have e : 1 ≤ Nat.log 2 (n+2) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by norm_num)
  have c : 2 ≤ digits (n+2) := Nat.succ_le_succ e
  exact le_trans (by nlinarith : 3*n+2 ≤ (n+2)^2) (Nat.pow_le_pow_right (by omega) c)

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
