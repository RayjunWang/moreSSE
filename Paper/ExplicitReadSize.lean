import Paper.ExplicitRead

/-! # The input length at each stage of the scan -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem Read.residual (p : Read x n c y) : y = x/2^n := by
  induction p with
  | start => simp
  | take _ _ ih => rw [ih,Nat.div_div_eq_div_mul,pow_succ]

theorem Read.small (p : Read x n c y) : y ≤ x :=
  p.residual.le.trans (Nat.div_le_self ..)

theorem Read.when_nonzero (p : Read x n c y) (b : y ≠ 0) : n < digits x := by
  have t : 2^n ≤ x := by
    by_contra! u
    exact b (p.residual.trans (Nat.div_eq_of_lt u))
  have e : x ≠ 0 := (lt_of_lt_of_le (by positivity) t).ne'
  exact Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le (by decide) e).mpr t)

theorem Read.size (p : Read x n c y) : n ≤ digits x := by
  cases p with
  | start => exact Nat.zero_le _
  | take v h => exact v.when_nonzero h

theorem Read.done (p : Read x n c 0) : digits x ≤ n+1 := by
  have q : x < 2^n := by
    by_contra! u
    have h := Nat.div_pos u (by positivity)
    rw [← p.residual] at h
    omega
  by_cases v : x = 0
  · simp [v,digits]
  have t : Nat.log 2 x < n := by
    by_contra! z
    exact q.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) z).trans (Nat.pow_log_le_self _ v))
  unfold digits
  omega

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
