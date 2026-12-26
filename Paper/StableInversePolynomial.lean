import Paper.StableRestrict
import Paper.StableLiftTime

/-! # A polynomial representing the inverse on the stable summand -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {P Q t u x y : E} {m n k j q d : ℕ}

theorem RangeAt.inverse_right (p : RangeAt t P (n+1)) (a : t*u=d • P)
    (b : P*u=u) : u*t=d • P := by
  apply p.cancel (by rw [← mul_assoc,b]) (by rw [mul_smul_comm,p.idem])
  rw [← mul_assoc,a,smul_mul_assoc,mul_smul_comm,p.comm.eq]

theorem Projection.polynomial_inverse [Algebra ℚ E] [FiniteDimensional ℚ E]
    (p : Projection t P (n+1)) (a : finrank ℚ E ≤ n+1) (ρ : E →+* F)
    {y : F} (l : ρ P*y=y) (w : ρ t*y=d • ρ P) :
    ∃ f : Polynomial ℚ, ρ (Polynomial.aeval t f)=y := by
  let S := (Polynomial.aeval (R:=ℚ) t).range
  have u : t ∈ S := ⟨Polynomial.X,Polynomial.aeval_X _⟩
  obtain ⟨Q,v,b⟩ := p.restrict a S u
  subst P
  obtain ⟨z,h,_⟩ := v.integral_inverse (ρ.comp S.val.toRingHom) l w
  obtain ⟨f,r⟩ := z.property
  exact ⟨f,(congrArg ρ r).trans h⟩

end WilliamsSSE.Paper.StableOrder
end
