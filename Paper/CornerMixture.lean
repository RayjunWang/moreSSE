import Paper.CornerBlend

/-! # Finite convex combinations from closure under interpolation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

/-- A finite convex combination with explicitly indexed rational weights. -/
def Mixture (U : E → Prop) (x : E) :=
  ∃ (α : Type) (_ : Fintype α) (c : α → ℚ) (a : α → E),
    (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = 1 ∧ (∀ i, U (a i)) ∧ (∑ i, c i • a i) = x

variable {U : E → Prop}

theorem Mixture.one (a : U x) : Mixture U x := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => x,fun _ => zero_le_one,?_,
    fun _ => a,?_⟩ <;> simp

theorem Mixture.between (U : E → Prop) : Rounding.Between (Mixture U) := by
  rintro x y ⟨α,a,c,u,h₁,h₂,h₃,h₄⟩ ⟨β,b,d,v,k₁,k₂,k₃,k₄⟩ t p q
  refine ⟨α ⊕ β,inferInstance,Sum.elim (fun i => (1-t)*c i) (fun i => t*d i),
    Sum.elim u v,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact mul_nonneg (sub_nonneg.mpr q) (h₁ i)
    · exact mul_nonneg p (k₁ i)
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← Finset.mul_sum,h₂,k₂]
    ring
  · rintro (i|i)
    · exact h₃ i
    · exact k₃ i
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_smul,← Finset.smul_sum,h₄,k₄]

theorem Blend.finite (u : Blend U x) : Mixture U x :=
  u (Mixture U) (Mixture.between U) (fun _ a => Mixture.one a)

theorem Blend.translate {V : E → Prop} (u : Blend U x)
    (h : ∀ y, U y → V (e+y)) : Mixture V (e+x) := by
  apply u (fun y => Mixture V (e+y)) _ (fun y b => Mixture.one (h y b))
  intro y z a b t p q
  have r := Mixture.between V (e+y) (e+z) a b t p q
  have he : (1-t) • e + t • e = e := by rw [← add_smul,sub_add_cancel,one_smul]
  rw [smul_add,smul_add,add_add_add_comm,he] at r
  exact r

end WilliamsSSE.Paper.Corner
end
