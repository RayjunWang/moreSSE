import Paper.ExplicitRun

/-! # Charging both the input scan and the two local moves per instruction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j t T x y : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem exponent_linear (n : ℕ) : 4*n+4 ≤ exponent n := by
  have e : 1 ≤ Nat.log 2 (n+2) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by norm_num)
  have d : 2 ≤ digits (n+2) := Nat.succ_le_succ e
  exact le_trans (by nlinarith : 4*n+4 ≤ (n+2)^2) (Nat.pow_le_pow_right (by omega) d)

theorem short_tape (P : Polynomial ℕ) (h : i ≤ n) :
    2*(n+(3*i+2)+1) < 2^(min ((polynomial P).eval n) (exponent n)) := by
  have l : 4*n+4 ≤ min ((polynomial P).eval n) (exponent n) :=
    le_min (by rw [evaluate]; omega) (exponent_linear n)
  have u := pow_extra 0 (4*n+3)
  rw [Nat.zero_add,pow_zero] at u
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) l)
  rw [show 4*n+4 = 4*n+3+1 by omega,pow_succ]
  omega

theorem long_tape (h : threshold P ≤ n) (g : t < 2^P.eval n) :
    2*(n+(t+4*threshold P+2)+1) < 2^(min ((polynomial P).eval n) (exponent n)) := by
  have u := pow_extra (P.eval n) (4*n+2)
  rw [min_eq_left (majorant h),evaluate,
    show P.eval n+4*n+4=P.eval n+(4*n+2)+1+1 by omega,pow_succ,pow_succ]
  omega

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
