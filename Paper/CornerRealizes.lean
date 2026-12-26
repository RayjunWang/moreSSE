import Paper.CornerActionSign
import Paper.CornerContinue
import Paper.ComparisonStates

/-! # An actual lag witness, with the realizing-word condition when available -/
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
open Matrix Williams.PositiveDelay Williams.Components WilliamsSSE.Filtered
variable {J K P₀ : Type} [Fintype J] [LinearOrder J] [Fintype K] [DecidableEq K] [PartialOrder P₀] [Fintype P₀] [DecidableEq P₀]
  {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l₁ : J → P₀} {l₂ : K → P₀}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ} {η θ q b₀ t₁ t₂ : ℕ}

theorem lag_realizes [Finite S] [I.IsTwoSided] (w : Reduction Λ Ω π z h)
    (p : SectionSize Λ o o' π T) (a : Forms.Integral Ω.toAddSubgroup o')
    (mu : Forms.ProductBound o r) (g : Forms.Fits r α) (l : Forms.Fits B β) (u : Forms.Fits T δ)
    (O : Object Λ z e) (W : Object Λ z f) (b : limited o B e) (c : limited o B f)
    (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (a₀ : Forms.Integral Λ.toAddSubgroup o) (cv : Cover Λ o H I)
    (F₀ : Input Ω (π z) o' d r₀) (v : limited o' L (π e)) (v' : limited o' L (π f))
    (de : finrank ℚ (part (π e)) = n₀) (df : finrank ℚ (part (π f)) = n₀)
    (t : Colors (π e) (π f) σ τ) (qs : Forms.Fits (Nat.card S) κ)
    (r' : Forms.Fits r₀ α₀) (l' : Forms.Fits L β₀) (d' : Forms.Fits d γ)
    (h' : Forms.Fits H ρ)
    (x : Pair Λ z e f) (pos : τ (π x.forward)=0)
    (obs : Observation Λ o (combined A D) ψ η θ) (p₁ : Sees (combined A D) ψ e e (σ ∘ π)) (p₂ : Sees (combined A D) ψ e f (τ ∘ π))
    (a₁ : Linear.Frame A l₁ q) (d₁ : Linear.Frame D l₂ q)
    (w₁ : Clock Λ z (combined A D) ψ (Filtered.time (block_time a₁ d₁)) q b₀)
    (u₁ : Mark ψ (Filtered.time (block_time a₁ d₁)) b₀ e (Filtered.fst A D l₁ l₂))
    (v₁ : Mark ψ (Filtered.time (block_time a₁ d₁)) b₀ f (Filtered.snd A D l₁ l₂)) (pq : 0<q)
    (q₁ : Forms.Fits q t₁) (q₂ : Forms.Fits b₀ t₂)
    (ra : Recurrent A) :
    ∃ N U V, 0<N ∧ Forms.Fits N (lagBits (Fintype.card (J ⊕ K)) s s₀ n₀ α β γ δ η θ ρ α₀ β₀ κ (κ+Comparisons.stateBits (Fintype.card J)) h t₁ t₂) ∧
      Lag A D U V N ∧ (WordLift a₁ d₁ ψ x.forward → Realizes A D U) := by
  obtain ⟨a₂,v₂⟩ := Comparisons.card_states ra a₁ pq D
  let _ := a₂
  have g' : Forms.Fits (Nat.card (S × Linear.Space A D l₁ q))
      (κ+Comparisons.stateBits (Fintype.card J)) := by
    rw [Nat.card_prod];exact qs.mul v₂
  obtain ⟨ρ₁,v₃⟩ := continuation (f:=f) O obs w₁ u₁ w.mem
  obtain ⟨φ,hφ⟩ := with_sign t ρ₁ (Linear.state D 1)
  have ok (y : Pair Λ z e f) (r : Same φ (0,Linear.state D 1) x y) :
      τ (π y.forward)=0 := (hφ x y r).1.trans pos
  obtain ⟨N,U,V,p₃,p₄,q₃,y,s₁,m,X,w₃,t₃⟩ :=
    lag_at w p a mu g l u O W b c i nil a₀ cv F₀ v v' de df φ (0,Linear.state D 1)
      t qs r' l' d' g' h' x ok obs p₁ p₂ a₁ d₁ w₁ u₁ v₁ pq q₁ q₂
  exact ⟨N,U,V,p₃,p₄,q₃,fun wx => (v₃ x wx y (hφ _ _ s₁).2).realizes w₃ t₃⟩

end WilliamsSSE.Paper.Corner
end
