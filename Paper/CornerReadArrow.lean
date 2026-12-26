import Paper.CornerClockRead

/-! # The cleared matrices retain their support and products -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
open Williams.PositiveDelay WilliamsSSE.Filtered
variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℕ}
  {ψ : E →ₗ[ℚ] Matrix J J ℚ} {η θ q c : ℕ}
  {R : Subring (Matrix J J ℤ)} {T U V X Y : R}

theorem Mark.power (p : Mark ψ T c e U) (h : c ≤ n) :
    Reads ψ T n e (T^n*U) := by
  simpa only [Nat.sub_add_cancel h,← mul_assoc,← pow_add] using p.full.later (n-c)

theorem Reads.arrow (a : Observation Λ o A ψ η θ)
    (u : Mark ψ T c e U) (v : Mark ψ T c f V) (b : Arrow e f x)
    (p : Reads ψ T n x X) : Arrow U V X := by
  have l : up U.val * ψ x = ψ x := by
    conv_lhs => rhs;rw [← b.src,a.product]
    rw [← mul_assoc,u.left,← a.product,b.src]
  have r : ψ x * up V.val = ψ x := by
    conv_lhs => lhs;rw [← b.dst,a.product]
    rw [mul_assoc,v.right,← a.product,b.dst]
  have t : Commute (up T.val^n) (up U.val) :=
    ((u.commute.map R.subtype).map up).pow_left n
  constructor <;> apply Subtype.ext <;> apply up_injective
  · rw [Subring.coe_mul,map_mul,p,← mul_assoc,← t.eq,mul_assoc,l]
  rw [Subring.coe_mul,map_mul,p,mul_assoc,r]

theorem Reads.product (a : Observation Λ o A ψ η θ) (w : Clock Λ z A ψ T q c)
    (p : Reads ψ T n x X) (h : Reads ψ T m y Y) : Reads ψ T (n+m) (x*y) (X*Y) := by
  have t : Commute (up T.val^m) (ψ x) := by
    rw [w.val,← pow_mul]
    exact (show Commute (timeOf A) (ψ x) from a.comm x).pow_left _
  rw [Reads,Subring.coe_mul,map_mul,p,h,pow_add,a.product,mul_assoc,
    ← mul_assoc (ψ x),← t.eq,mul_assoc,mul_assoc]

theorem Reads.good (w : Clock Λ z A ψ T q c)
    (p : Reads ψ T n x X) (h : Rounding.Good (timeOf A) j (ψ x)) (d : j ≤ q*n) :
    Good X.val := by
  have v : Rounding.Good (timeOf A) 0 (up X.val) := by
    intro i k
    rw [pow_zero,Matrix.one_mul,p,w.val,← pow_mul]
    exact h.mono (positive_time A) d i k
  simpa using (integral_good (A:=A)).mp v

end WilliamsSSE.Paper.Corner
end
