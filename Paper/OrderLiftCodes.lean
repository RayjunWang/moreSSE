import Paper.OrderSection

/-! # The second part of the output list lifts the quotient generators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module Matrix
variable {E F : Type} [Ring E] [Ring F] [Algebra ℚ E] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →ₐ[ℚ] F} {h s n m r d B H : ℕ} {a : Central Λ z} {b : Central Ω (π z)}
  {o : Basis (Fin s) ℚ E} {c : Basis (Fin n) ℚ F} {I : Ideal E}

variable {y : E} {J : F →ₗ[ℚ] E}

theorem lift_forward (a : Central Λ z) (b : Central Ω (π z))
    (p : Forms.Integral Ω.toAddSubgroup c) (j : Section Λ Ω π J)
    (e : z*y=1) (x : ringAt b) :
    let k := exponent (vec c x.val)
    let t := y^k * J ((π z)^k * x.val)
    t ∈ ringAt a ∧ π t = x.val := by
  intro k t
  refine ⟨(ringAt a).mul_mem ((ringAt a).pow_mem (inverse_mem a e) k)
    (embed a (j.integral _ (clears_vec p b x))),?_⟩
  have r : y^k*z^k=1 := by
    rw [((a.comm y).pow_right k).pow_left k |>.symm.eq,← (a.comm y).mul_pow,e,one_pow]
  have t₁ := congrArg π r
  rw [map_mul,map_pow,map_pow,map_one] at t₁
  unfold t
  rw [map_mul,map_pow,j.inverse,← mul_assoc,t₁,one_mul]

theorem lift_code (a : Central Λ z) (b : Central Ω (π z))
    (w : Reduction Λ Ω π.toRingHom z h) (p : Forms.Integral Ω.toAddSubgroup c)
    (j : Section Λ Ω π J) (o : Basis (Fin s) ℚ E)
    (e : z*y=1) (v : (ringAt b)ˣ) :
    ∃ u : (ringAt a)ˣ, down a b w u=v ∧ enc o u =
      liftCode (left o y) (lin c o J) (left c (π z)) (enc c v) := by
  obtain ⟨m,t⟩ := lift_forward a b p j e v.val
  obtain ⟨u,h,g⟩ := lift_unit (a:=a) (v:=v) w (x:=⟨_,m⟩) t
  refine ⟨u,g,?_⟩
  unfold enc liftCode
  simp only [left_pow,lin_vec,h]

end WilliamsSSE.Paper.OrderLocalization
end
