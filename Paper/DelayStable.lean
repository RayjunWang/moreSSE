import Paper.DelayGrowth

/-! # Inverting a signed rectangle on the eventual image -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}


abbrev Z (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

def stationary (R : Z m n) (B : Mat n n) := R * ints B ^ n

structure At (A : Mat m m) (B : Mat n n) (R : Z m n) (k a : ℕ)
    (P : Mat m n) (Q : Mat n m) : Prop where
  word : Products A B k P Q
  eq : ints P = R * (ints B)^a

namespace At
variable (w : At A B R k a P Q)
include w

theorem clears : ints A * stationary R B = stationary R B * ints B := by
  have e := (PositiveDelay.lag_iff.mpr w.word.lag).forward
  rw [w.eq] at e
  have h : (ints A * R - R * ints B) * (ints B)^a = 0 := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc R,← pow_succ',pow_succ,
      ← Matrix.mul_assoc R,e,sub_self]
  have t := clear_right h (n:=n) (by simp)
  rw [Matrix.sub_mul,sub_eq_zero,Matrix.mul_assoc,Matrix.mul_assoc R,← pow_succ',
    pow_succ,← Matrix.mul_assoc R] at t
  exact t

theorem recovers : ints Q * (ints A)^a * stationary R B = (ints B)^(n+k) := by
  have e : (ints A)^a * stationary R B = ints P * (ints B)^n := by
    rw [intertwine w.clears,w.eq,stationary,Matrix.mul_assoc,Matrix.mul_assoc,← pow_add,
      ← pow_add,Nat.add_comm n]
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,(PositiveDelay.lag_iff.mpr w.word.lag).second,
    ← pow_add,Nat.add_comm]

theorem inverse {W : Z n m} {b : ℤ}
    (e : stationary R B * W * stationary R B = b • stationary R B) :
    (ints B)^n * W * stationary R B = b • (ints B)^n := by
  have s : stationary R B * (W * stationary R B - b • (1 : Z n n)) = 0 := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,e,Matrix.mul_smul,Matrix.mul_one,sub_self]
  have h : (ints B)^(n+k) * (W * stationary R B - b • (1 : Z n n)) = 0 := by
    rw [← w.recovers,Matrix.mul_assoc,s,Matrix.mul_zero]
  have x := clear_left h (n:=n) (by simp)
  rw [Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_smul,Matrix.mul_one,sub_eq_zero] at x
  exact x

theorem evaluate {T : Z n m} {b : ℤ}
    (p : n ≤ a) (t : T * stationary R B = b • (ints B)^n) :
    T * ints (P * B^k) = b • ints (B^(a+k)) := by
  have e : T * ints P = b • (ints B)^a := by
    unfold stationary at t
    rw [w.eq,← Nat.add_sub_of_le p,pow_add,← Matrix.mul_assoc R,← Matrix.mul_assoc T,t,
      Matrix.smul_mul]
  rw [ints_mul,← Matrix.mul_assoc,e,Matrix.smul_mul,ints_pow,ints_pow,pow_add]

theorem small : Ge (LagSearch.limit A B k) (P*B^k) := by
  rw [← Components.commute w.word.lag.left]
  exact LagSearch.rect_bound w.word.lag

end At

end WilliamsSSE.Paper.Words.Delay
