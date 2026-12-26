import Paper.OrderSampleCodes
import Paper.CornerDenominator

/-! # An integral section and a clearing exponent for each quotient coordinate vector -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module Matrix
variable {E F : Type} [Ring E] [Ring F] [Algebra ℚ E] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →ₐ[ℚ] F} {h s n m r d B H : ℕ} {a : Central Λ z} {b : Central Ω (π z)}
  {o : Basis (Fin s) ℚ E} {c : Basis (Fin n) ℚ F} {I : Ideal E}

structure Section (Λ : Subring E) (Ω : Subring F) (π : E →ₐ[ℚ] F) (J : F →ₗ[ℚ] E) :
    Prop where
  inverse : ∀ y, π (J y)=y
  integral : ∀ y ∈ Ω, J y ∈ Λ

theorem section_of_basis (w : Reduction Λ Ω π.toRingHom z h)
    (p : Forms.Integral Ω.toAddSubgroup c) :
    ∃ J, Section Λ Ω π J := by
  choose v a t using fun i => w.onto (c i) (p.1 i)
  refine ⟨c.constr ℚ v,fun y => ?_,fun y hy => ?_⟩
  · rw [Basis.constr_apply_fintype,map_sum]
    change ∀ i, π (v i) = c i at t
    simp only [map_smul,t]
    exact c.sum_repr y
  rw [Basis.constr_apply_fintype]
  apply Λ.sum_mem
  intro i _
  obtain ⟨m,q⟩ := p.2 y hy i
  change c.repr y i • v i ∈ Λ
  rw [q]
  exact Corner.scaled_mem (a i) m

theorem clears_vec (p : Forms.Integral Λ.toAddSubgroup o)
    (a : Central Λ z) (x : ringAt a) :
    z ^ exponent (vec o x.val) * x.val ∈ Λ := by
  let m : ℤ := denom (vec o x.val)
  have h : m ≠ 0 := by
    unfold m
    exact_mod_cast (denom_pos (vec o x.val)).ne'
  have e : (m:ℚ) • x.val ∈ Λ := by
    unfold m
    rw [Int.cast_natCast]
    exact clearing p x.val
  apply clears_by p a.mem h e x.property
  simp only [m,Int.natAbs_natCast,exponent,le_refl]

end WilliamsSSE.Paper.OrderLocalization
end
