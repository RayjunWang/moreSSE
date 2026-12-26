import Paper.CornerShiftPair

/-! # A prescribed finite tuple and the explicit exponential lag budget -/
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
open Matrix Williams.PositiveDelay Williams.Components WilliamsSSE.Filtered
variable {J K P₀ : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [PartialOrder P₀]
  {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l₁ : J → P₀} {l₂ : K → P₀}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ} {η θ q b₀ t₁ t₂ : ℕ}

def lagBits (D s s₀ n₀ α β γ δ η θ ρ α₀ β₀ κ ν h t₁ t₂ : ℕ) :=
  let ℓ := allowance s₀ n₀ α₀ β₀ γ
  let u := durationBits D s s₀ n₀ α β γ δ η θ ρ α₀ β₀ κ ν h
  seBits t₁ t₂ (costBits s₀ n₀ ℓ ν h) u

theorem short_lag [Finite S] [I.IsTwoSided] (w : Reduction Λ Ω π z h)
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
    (obs : Observation Λ o (combined A D) ψ η θ) (p₁ : Sees (combined A D) ψ e e (σ ∘ π)) (p₂ : Sees (combined A D) ψ e f (τ ∘ π))
    (a₁ : Linear.Frame A l₁ q) (d₁ : Linear.Frame D l₂ q)
    (w₁ : Clock Λ z (combined A D) ψ (Filtered.time (block_time a₁ d₁)) q b₀)
    (u₁ : Mark ψ (Filtered.time (block_time a₁ d₁)) b₀ e (Filtered.fst A D l₁ l₂))
    (v₁ : Mark ψ (Filtered.time (block_time a₁ d₁)) b₀ f (Filtered.snd A D l₁ l₂)) (pq : 0<q)
    (q₁ : Forms.Fits q t₁) (q₂ : Forms.Fits b₀ t₂) :
    ∃ N U V, 0<N ∧ Forms.Fits N (lagBits (Fintype.card (J ⊕ K)) s s₀ n₀ α β γ δ η θ ρ α₀ β₀ κ ν h t₁ t₂) ∧
      Lag A D U V N ∧ ∃ y, χ y=χ x ∧ ∃ n X,
        Reads ψ (Filtered.time (block_time a₁ d₁)) n y.forward X ∧ ints U=X.val.toBlocks₁₂ := by
  obtain ⟨y,eq,k,j,lk,lj,cl,r⟩ := small_delay w p a mu g l u O W b c i nil a₀ cv F₀ v v' de df φ χ law t qs r' l' d' g' h' x pos obs p₁ p₂
  obtain ⟨X,Y,hx,_,U,V,uu,_,lag⟩ := shift_pair a₁ d₁ obs w₁ u₁ v₁ pq cl r
  refine ⟨_,U,V,?_,se_bits q₁ q₂ lk lj,lag,y,eq,_,X,hx,uu⟩
  exact Nat.mul_pos pq (by unfold sizeTime;omega)

end WilliamsSSE.Paper.Corner
end
