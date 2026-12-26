import Paper.CornerLiftPiece

/-! # Lifting the whole positive product without multiplying the size bounds -/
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
variable {S : Type} [AddCommGroup S] {σ τ : F → S}

theorem lift_pieces (w : Reduction Λ Ω π z h)
    (p : SectionSize Λ o o' π T) (a : Forms.Integral Ω.toAddSubgroup o')
    (m : Forms.ProductBound o r) (g : Forms.Fits r α) (l : Forms.Fits B β) (u : Forms.Fits T δ)
    (O : Object Λ z e) (W : Object Λ z f) (b : limited o B e) (c : limited o B f)
    {q : Fraction (π e) (π f)} (d : Pieces (Small Ω o' ℓ σ) (Small Ω o' ℓ τ) k q) :
    let L := liftBits s s₀ α β δ ℓ h
    ∃ v : Fraction e f, Pieces (Small Λ o L (σ ∘ π)) (Small Λ o L (τ ∘ π)) k v ∧
      π v.forward=q.forward := by
  intro L
  induction d with
  | last t =>
    obtain ⟨v,l,y⟩ := lift_piece w p a m g l u O W b c t
    exact ⟨v,.last l,y⟩
  | @first q t k r _ ih =>
    obtain ⟨v,l,y⟩ := lift_piece w p a m g l u O O b b r
    obtain ⟨s,h,z⟩ := ih
    refine ⟨v.paste s,.first l h,?_⟩
    exact (map_mul π v.forward s.forward).trans (congrArg₂ (· * ·) y z)

end WilliamsSSE.Paper.Corner
end
