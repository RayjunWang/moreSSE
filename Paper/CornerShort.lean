import Paper.CornerChain

/-! # Positive short products with any prescribed finite comparison -/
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
variable {n₀ N r₀ m₀ κ ν α₀ β₀ ρ : ℕ}
  {G : Type} [Group G] [Finite G]

theorem short_product [Finite S] [I.IsTwoSided] (w : Reduction Λ Ω π z h)
    (p : SectionSize Λ o o' π T) (a : Forms.Integral Ω.toAddSubgroup o')
    (mu : Forms.ProductBound o r) (g : Forms.Fits r α) (l : Forms.Fits B β) (u : Forms.Fits T δ)
    (O : Object Λ z e) (W : Object Λ z f) (b : limited o B e) (c : limited o B f)
    (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (a₀ : Forms.Integral Λ.toAddSubgroup o) (cv : Cover Λ o H I)
    (F₀ : Input Ω (π z) o' d r₀) (v : limited o' L (π e)) (v' : limited o' L (π f))
    (de : finrank ℚ (part (π e)) = n₀) (df : finrank ℚ (part (π f)) = n₀)
    (φ : Loop O →* G) (χ : Pair Λ z e f → G)
    (law : ∀ y u, χ (y.adjust u) = χ y * φ u)
    (t : Colors (π e) (π f) σ τ) (qs : Forms.Fits (Nat.card S) κ)
    (r' : Forms.Fits r₀ α₀) (l' : Forms.Fits L β₀) (d' : Forms.Fits d γ)
    (g' : Forms.Fits (Nat.card G) ν) (h' : Forms.Fits H ρ)
    (x : Pair Λ z e f) (pos : ∀ y, χ y=χ x → τ (π y.forward)=0) :
    let ℓ := allowance s₀ n₀ α₀ β₀ γ
    let R := roomBits s₀ n₀ α₀ β₀
    let C := liftBits s s₀ α β δ (frameBits s₀ n₀ ℓ κ R) h
    ∃ y, χ y=χ x ∧ ∃ j k M, Forms.Fits j (pathBits s₀ n₀ ℓ ν) ∧
      Forms.Fits k (costBits s₀ n₀ ℓ ν h) ∧ Forms.Fits M (precisionBits s h α β ρ ν) ∧
      Factored o I (σ ∘ π) (τ ∘ π) j k C M y := by
  intro ℓ R C
  obtain ⟨b',c',p₁,p₂,y,y₁,m,k,m₀,k₀,sz⟩ :=
    witness O W w i nil a₀ mu cv b F₀ a v v' de df φ χ law r' l' d' g' x
  obtain ⟨j,len,q,q₀,q₁⟩ := path_lift w p a mu g l u O W b c p₁ p₂
    (room_size s₀ n₀ r' l') t qs sz (pos y y₁)
  obtain ⟨z,e₀,cl,h₁,h₂⟩ := close_pair O w i nil a₀ mu cv b φ χ law y sz.1 q q₁
  exact ⟨z,e₀.trans y₁,j,k,_,len.trans m₀,k₀,precision_bits s h g l h' g',cl,q,q₀,h₁,h₂⟩

end WilliamsSSE.Paper.Corner
end
