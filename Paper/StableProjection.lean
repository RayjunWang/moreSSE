import SSE

/-! # The stable idempotent of a central time in a rational algebra -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}

structure Projection (t P : E) (n : ℕ) : Prop where
  time : ∀ x, Commute t x
  left : P*t^n=t^n
  range : ∃ c, P=t^n*c

theorem projection [Algebra ℚ E] [FiniteDimensional ℚ E] (w : ∀ x, Commute t x)
    (p : finrank ℚ E ≤ n) : ∃ P, Projection t P n := by
  obtain ⟨c,v⟩ := stable t p
  exact ⟨t^n*c,w,v,c,rfl⟩

theorem Projection.right (p : Projection t P n) : t^n*P=t^n := ((p.time P).pow_left n).eq.trans p.left

theorem Projection.fixed (p : Projection t P n) : P*P=P := by
  obtain ⟨c,h⟩ := p.range
  conv_lhs => rhs;rw [h]
  rw [← mul_assoc,p.left,← h]

theorem Projection.central (p : Projection t P n) (x : E) : Commute P x := by
  obtain ⟨c,h⟩ := p.range
  have z := (p.time x).pow_left n
  have i : P*x*P=x*P := by
    have r : x*P=t^n*(x*c) := by rw [h,← mul_assoc,← z.eq,mul_assoc]
    rw [mul_assoc,r,← mul_assoc,p.left]
  have j : P*x*P=P*x := by
    have r : P*x=(c*x)*t^n := by
      rw [h,((p.time c).pow_left n).eq,mul_assoc,z.eq,mul_assoc]
    rw [r,mul_assoc,p.right]
  exact j.symm.trans i

def clock (t P : E) := t*P+(1-P)

theorem Projection.unit (p : Projection t P (n+1)) : ∃ v, v*clock t P=1 := by
  obtain ⟨c,h⟩ := p.range
  let v := t^n*c*P
  have y : v*P=v := by unfold v;rw [mul_assoc,p.fixed]
  have w : v*t=P := by
    rw [← (p.time v).eq]
    unfold v
    rw [← mul_assoc,← mul_assoc,← pow_succ',← h,p.fixed]
  refine ⟨v+(1-P),?_⟩
  have i : (1-P)*t*P=0 := by
    rw [← (p.time _).eq,mul_assoc,sub_mul,one_mul,p.fixed,sub_self,mul_zero]
  have j : (1-P)*(1-P)=1-P := by
    rw [mul_sub,mul_one,sub_mul,one_mul,p.fixed,sub_self,sub_zero]
  rw [clock,add_mul,mul_add,← mul_assoc,w,p.fixed,mul_sub,mul_one,y,sub_self,add_zero,
    mul_add,← mul_assoc,i,j,zero_add,add_sub_cancel]

end WilliamsSSE.Paper.StableOrder
end
