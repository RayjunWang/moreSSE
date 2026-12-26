import Paper.PhaseCharacter

/-! # A character descends to the image corner -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}

structure MultiplicativeOn (e : E) (μ : E → ℝ) : Prop where
  unit : μ e=1
  mul : ∀ {x y}, Arrow e e x → Arrow e e y → μ (x*y)=μ x*μ y

theorem Character.descend (a : Character e μ) (p : e*e=e)
    (w : Corner.Reduction Λ Ω π z h) (t : Function.Surjective π) :
    ∃ ν : F → ℝ, MultiplicativeOn (π e) ν ∧ ∀ x, Arrow e e x → ν (π x)=μ x := by
  choose l r using t
  let j := fun y => e*l y*e
  have c (y : F) : Arrow e e (j y) := corner_copy p _
  have g (y : F) (u : Arrow (π e) (π e) y) : π (j y)=y := by
    rw [show j y=e*l y*e from rfl,map_mul,map_mul,r,u.src,u.dst]
  have d (x : E) (u : Arrow e e x) : μ (j (π x))=μ x :=
    a.same w (c _) u (g _ (Corner.arrow π u))
  refine ⟨fun y => μ (j y),⟨(d _ ⟨p,p⟩).trans a.unit,?_⟩,d⟩
  intro x y u v
  have b := d _ ((c x).mul (c y))
  rw [map_mul,g _ u,g _ v,a.mul (c x) (c y)] at b
  exact b

theorem MultiplicativeOn.inverse (a : MultiplicativeOn e μ) (p : Fraction e e) :
    μ p.forward*μ p.back=1 := by rw [← a.mul p.src p.dst,p.left,a.unit]

end WilliamsSSE.Paper.PhaseColor
end
