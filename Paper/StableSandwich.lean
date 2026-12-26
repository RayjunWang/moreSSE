import Paper.StableRange

/-! # A single generalized inverse supplies the projected inverse of one time step -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}
variable [Algebra ℚ E] [FiniteDimensional ℚ E] {d : ℕ}

def sandwich (x y : E) (k : ℕ) := x^k*y*x^k

theorem RangeAt.step (p : RangeAt x P n) (a : finrank ℚ E ≤ n)
    (h : x^(n+n+1)*y*x^(n+n+1)=d • (x^(n+n+1))) :
    x*sandwich x y n=d • P := by
  let r := n+n+1
  have t : (x^r*y-d • (1:E))*x^r=0 := by rw [sub_mul,smul_mul_assoc,one_mul,h,sub_self]
  have wt : (x^r*y-d • (1:E))*x^n=0 := by
    have w : MulOpposite.op x^r*MulOpposite.op (x^r*y-d • (1:E))=0 := by
      rw [← MulOpposite.op_pow,← MulOpposite.op_mul,t,MulOpposite.op_zero]
    have rank : finrank ℚ Eᵐᵒᵖ ≤ n := (MulOpposite.opLinearEquiv ℚ (M:=E)).finrank_eq.symm.le.trans a
    apply MulOpposite.op_injective
    rw [MulOpposite.op_mul,MulOpposite.op_pow,MulOpposite.op_zero]
    exact WilliamsSSE.Order.zero_pow rank w
  rw [sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at wt
  have e : x^n*(x*sandwich x y n)=x^n*(d • (1:E)) := by
    rw [sandwich,← mul_assoc,← mul_assoc,← mul_assoc,← pow_succ,← pow_add,
      mul_smul_comm,mul_one,show n+1+n=r by unfold r;omega]
    exact wt
  have g := p.left e
  rw [← mul_assoc,← p.comm.eq,mul_assoc,sandwich,← mul_assoc P,← mul_assoc P,
    p.fixed,mul_smul_comm,mul_one] at g
  exact g

end WilliamsSSE.Paper.StableOrder
end
