import Paper.StableSandwich

/-! # Powers of the inverse lie in the original filtered algebra -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}
variable {d : ℕ}

theorem step_power (h : x*y=d • P) (t : P*y=y)
    (k : ℕ) : x^(k+1)*y^(k+1)=d^(k+1) • P := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',pow_succ y,← mul_assoc,mul_assoc x,ih,mul_smul_comm,smul_mul_assoc,
      mul_assoc x,t,h,smul_smul,pow_succ d (k+1)]

theorem Projection.integral_inverse (p : Projection t P (n+1)) (ρ : E →+* F)
    {y : F} (l : ρ P*y=y) (w : ρ t*y=d • ρ P) :
    ∃ v : E, ρ v=y ∧ t*v=d • P ∧ P*v=v := by
  obtain ⟨c,u⟩ := p.range
  have h : P=c*t^n*t := by rw [mul_assoc,← pow_succ,← ((p.time c).pow_left _).eq,← u]
  have i : P*(c*t^n*P)=c*t^n*P := by
    rw [← mul_assoc,(p.central _).eq,mul_assoc,p.fixed]
  refine ⟨d • (c*t^n*P),?_,?_,by rw [mul_smul_comm,i]⟩
  · rw [map_nsmul,map_mul]
    calc
      _ = ρ (c*t^n)*(d • ρ P) := (mul_smul_comm _ _ _).symm
      _ = y := by rw [← w,← mul_assoc,← map_mul,← h,l]
  rw [mul_smul_comm,← mul_assoc,(p.time _).eq,← h,p.fixed]

theorem Projection.scalar (p : Projection t P n) (g : x ∈ Λ) (l : t*x=d • P) (w : P*x=x) :
    ∃ v ∈ adjoin Λ p, clock t P*v=d • (1:E) := by
  have y : clock t P*x=d • P := by
    rw [clock,add_mul,mul_assoc,w,l,sub_mul,one_mul,w,sub_self,add_zero]
  have h : clock t P*(1-P)=1-P := by
    rw [clock,add_mul,mul_assoc,mul_sub,mul_one,p.fixed,sub_self,mul_zero,zero_add,
      mul_sub,mul_one,sub_mul,one_mul,p.fixed,sub_self,sub_zero]
  have f := (adjoin Λ p).sub_mem (adjoin Λ p).one_mem (projection_mem p Λ)
  refine ⟨_,(adjoin Λ p).add_mem (includes p _ g) ((adjoin Λ p).nsmul_mem f d),?_⟩
  rw [mul_add,y,mul_smul_comm,h,← smul_add,add_sub_cancel]

end WilliamsSSE.Paper.StableOrder
end
