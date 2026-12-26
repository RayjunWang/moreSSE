import Paper.CornerPreimage

/-! # Projecting small lifts into the appropriate corners -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
variable {a b d ℓ α β γ : ℕ}
variable [Algebra ℚ F] {s₀ T t₀ δ : ℕ} {o' : Basis (Fin s₀) ℚ F} {X : F}

def projectBits (s s₀ α β δ ℓ : ℕ) :=
  mulBits s α (mulBits s α β (s₀+(ℓ+δ))) β

theorem preimage_arrow (p : SectionSize Λ o o' π T) (a : Forms.Integral Ω.toAddSubgroup o')
    (m : Forms.ProductBound o r) (g : Forms.Fits r α) (l : Forms.Fits B β) (u : Forms.Fits T δ)
    (O : Object Λ z e) (W : Object Λ z f) (b : limited o B e) (c : limited o B f)
    (q : Arrow (π e) (π f) X) (d : Den Ω o' ℓ ℓ X) :
    let t := projectBits s s₀ α β δ ℓ
    ∃ x, Arrow e f x ∧ π x=X ∧ Den Λ o t t x := by
  intro t
  obtain ⟨y,j,h⟩ := preimage_den p a u d
  refine ⟨e*y*f,⟨by rw [← mul_assoc,← mul_assoc,O.idemp],by rw [mul_assoc,W.idemp]⟩,?_,?_⟩
  · rw [map_mul,map_mul,j,q.src,q.dst]
  exact ((Den.single O.mem b l).mul m g h).mul m g (Den.single W.mem c l)

end WilliamsSSE.Paper.Corner
end
