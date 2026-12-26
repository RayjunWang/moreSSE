import Paper.CornerAtomic

/-! # Small rational factors preserving an arbitrary point in a finite action -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

variable [Algebra ℚ F] {s₀ T t₀ δ : ℕ} {o' : Basis (Fin s₀) ℚ F}
  {S : Type} [AddCommGroup S] {σ τ : F → S}
  {n₀ N κ ρ ℓ α β η b₀ : ℕ} {G : Type} [Finite G]

/-- The factor count in Pieces is the number of source loops. There is
one additional factor from the source object to the target object. -/
theorem small_factors [I.IsTwoSided] [Finite S] (w : Reduction Λ Ω π z h)
    (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (p : SectionSize Λ o o' π T) (a : Forms.Integral Ω.toAddSubgroup o')
    (a₀ : Forms.Integral Λ.toAddSubgroup o) (cv : Cover Λ o H I)
    (mu : Forms.ProductBound o r) (g : Forms.Fits r α) (l : Forms.Fits B β)
    (u : Forms.Fits T δ) (d : Forms.Fits H η)
    (O : Object Λ z e) (W : Object Λ z f) (b : limited o B e) (c : limited o B f)
    {b' : Basis (Fin n₀) ℚ (part (π e))} {c' : Basis (Fin n₀) ℚ (part (π f))}
    (v : BasisSize Ω o' (π e) b' N) (v' : BasisSize Ω o' (π f) c' N)
    (rho : Forms.Fits N ρ) (t : Colors (π e) (π f) σ τ) (qs : Forms.Fits (Nat.card S) κ)
    {y : Pair Λ z e f} (sz : Sized w b' c' o' ℓ m k y) (pos : τ (π y.forward) = 0)
    (action : Loop O →* Equiv.Perm G) (ξ : G) (card : Forms.Fits (Nat.card G) b₀) :
    let C := liftBits s s₀ α β δ (frameBits s₀ n₀ ℓ κ ρ) h
    let L := atomBits s h α β (precisionBits s h α β η b₀)
    ∃ v : Loop O, action v ξ=ξ ∧ v.val.forward ∈ Λ ∧ v.val.back ∈ Λ ∧
      ∃ j ≤ m, ∃ (q : Fraction e f) (z' : Fraction e e),
        Pieces (Small Λ o C (σ ∘ π)) (Small Λ o C (τ ∘ π)) j q ∧
        v.val.forward*y.forward=z'.forward*q.forward ∧
        y.back*v.val.back=q.back*z'.back ∧
        Mixture (Atom Λ o e L (σ ∘ π)) z'.forward ∧
        Mixture (Atom Λ o e L (σ ∘ π)) z'.back := by
  intro C L
  obtain ⟨j,m₀,q,z₀,z₁⟩ := path_lift w p a mu g l u O W b c v v' rho t qs sz pos
  obtain ⟨v₀,p₀,f₁,f₂⟩ := close_integral O w i nil a₀ mu cv b action ξ y q z₁
  obtain ⟨r₁,r₂,r₃⟩ := integral_fix p₀
  have q₀ := gap_eq (y.adjust v₀) q
  have fit := atom_bits s h g l (precision_bits s h g l d card)
  have unit := t.zero (by rw [← map_mul,O.idemp])
  have r₀ := fun x => (i x).mp
  exact ⟨v₀,r₁,r₂,r₃,j,m₀,q,gap (y.adjust v₀) q,z₀,q₀.1.symm,q₀.2.symm,
    f₁.atoms O w r₀ mu b fit unit,f₂.atoms O w r₀ mu b fit unit⟩

end WilliamsSSE.Paper.Corner
end
