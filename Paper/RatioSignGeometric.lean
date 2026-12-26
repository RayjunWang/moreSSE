import Paper.RatioSignLoss

/-! # Iteration in groups of steps gives geometric decay -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.RatioSign
open Matrix Williams Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {V : Matrix J I ℤ}
  {m n d u v q k l : ℕ}

theorem persists (hc : Bright C) (hd : Bright D) (p : Uniform Z) (n : ℕ) :
    Uniform (C^n * Z * D^n) := by
  induction n with
  | zero => simpa using p
  | succ n ih => rw [both_step]; exact propagate hc hd ih

theorem half (hc : Bright C) (hd : Bright D) (hb : 0 < d)
    (h : Balanced C D d) (hu : ¬ Uniform (C^(d^2) * Z * D^(d^2))) :
    Lower ((2:ℤ) • mag (C^(d^2) * Z * D^(d^2))) (C^(d^2) * mag Z * D^(d^2)) := by
  intro i j
  have t := losses hc hd (by exact_mod_cast hb : 1 ≤ (d:ℤ)) h _ hu i j
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Nat.cast_pow,
    ← two_mul,mul_comm (2:ℤ),mul_assoc] at t
  rw [Matrix.smul_apply,smul_eq_mul]
  exact le_of_mul_le_mul_left t (by positivity)

theorem combine (C : Matrix I I ℤ) (D : Matrix J J ℤ) (Z : Matrix I J ℤ) (s t : ℕ) :
    C^(s+t) * Z * D^(s+t) = C^t * (C^s * Z * D^s) * D^t := by
  rw [Nat.add_comm,pow_add C,Nat.add_comm t,pow_add D]
  simp only [Matrix.mul_assoc]

theorem geometric (hc : Bright C) (hd : Bright D) (hb : 0 < d)
    (h : Balanced C D d) (n : ℕ) (hu : ¬Uniform (C^(n*d^2) * Z * D^(n*d^2))) :
    Lower ((2:ℤ)^n • mag (C^(n*d^2) * Z * D^(n*d^2)))
      (C^(n*d^2) * mag Z * D^(n*d^2)) := by
  induction n with
  | zero => simp [Lower]
  | succ n ih =>
    rw [Nat.succ_mul,combine] at hu
    have prev := ih (fun a => hu (persists hc hd a _))
    have x := (prev.left (hc.good.pow (d^2))).right (hd.good.pow (d^2))
    rw [Matrix.mul_smul,Matrix.smul_mul] at x
    have y := (half hc hd hb h hu).scale (pow_nonneg (by decide : (0:ℤ)≤2) n)
    rw [smul_smul,← pow_succ] at y
    rw [Nat.succ_mul,combine,combine C D (mag Z)]
    exact y.trans x

end WilliamsSSE.Paper.RatioSign
