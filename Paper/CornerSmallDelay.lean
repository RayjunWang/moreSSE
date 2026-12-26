import Paper.CornerBoth

/-! # Small clearing and two-sided nonnegative delay for any finite comparison -/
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
variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℕ}
  {ψ : E →ₗ[ℚ] Matrix J J ℚ} {η θ : ℕ}

def durationBits (D s s₀ n₀ α β γ δ η θ ρ α₀ β₀ κ ν h : ℕ) :=
  let ℓ := allowance s₀ n₀ α₀ β₀ γ
  let R := roomBits s₀ n₀ α₀ β₀
  let C := liftBits s s₀ α β δ (frameBits s₀ n₀ ℓ κ R) h
  elapsedBits D s η θ C (pathBits s₀ n₀ ℓ ν) β (precisionBits s h α β ρ ν)

theorem small_delay [Finite S] [I.IsTwoSided] (w : Reduction Λ Ω π z h)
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
    (x : Pair Λ z e f) (pos : ∀ y, χ y=χ x → τ (π y.forward)=0)
    (obs : Observation Λ o A ψ η θ) (p₁ : Sees A ψ e e (σ ∘ π)) (p₂ : Sees A ψ e f (τ ∘ π)) :
    let ℓ := allowance s₀ n₀ α₀ β₀ γ
    let D := durationBits (Fintype.card J) s s₀ n₀ α β γ δ η θ ρ α₀ β₀ κ ν h
    ∃ y, χ y=χ x ∧ ∃ k j, Forms.Fits k (costBits s₀ n₀ ℓ ν h) ∧ Forms.Fits j D ∧
      Cleared Λ z k y.forward y.back ∧ Both A ψ j y := by
  intro ℓ D
  obtain ⟨y,E₁,j,k,M,lj,lk,t₀,q⟩ :=
    short_product w p a mu g l u O W b c i nil a₀ cv F₀ v v' de df φ χ law t qs r' l' d' g' h' x pos
  have f := q.both obs p₁ p₂ (fun _ r => p₁.radical w O i t r) O b l t₀
  exact ⟨y,E₁,k,_,lk,elapsed_bits _ _ _ _ _ _ _ lj,q.1,f⟩

end WilliamsSSE.Paper.Corner
end
