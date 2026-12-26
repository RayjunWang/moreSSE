import Paper.ExplicitPower

/-! # Front-end step and stack bounds -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem work_min (P : Polynomial ℕ) (n : ℕ) : n+1 ≤ (polynomial P).eval n := by
  rw [evaluate]; omega

theorem scan_budget (h : i ≤ n) : 3*i+2 < 2^(min ((polynomial P).eval n) (exponent n)) := by
  have z : 3*i+2 ≤ min ((polynomial P).eval n) (exponent n) := by
    apply le_min
    · rw [evaluate]; omega
    exact le_trans (by omega) (lower n)
  exact z.trans_lt Nat.lt_two_pow_self

theorem pow_extra (b d : ℕ) : 2^b+d ≤ 2^(b+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc b d 1,pow_succ]
    have : 0 < 2^(b+d) := by positivity
    omega

theorem full_budget (g : threshold P ≤ n) (r : t < 2^P.eval n) :
    t + 4*threshold P + 2 < 2^(min ((polynomial P).eval n) (exponent n)) := by
  rw [min_eq_left (majorant g),evaluate,add_assoc _ (4*n)]
  exact lt_of_lt_of_le (by omega) (pow_extra (P.eval n) (4*n+4))

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
