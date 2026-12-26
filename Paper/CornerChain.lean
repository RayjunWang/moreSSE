import Paper.CornerLiftAll

/-! # A positive factorization lifting the exact quotient path -/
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

theorem path_lift [Finite S] (w : Reduction Λ Ω π z h)
    (p : SectionSize Λ o o' π T) (a : Forms.Integral Ω.toAddSubgroup o')
    (mu : Forms.ProductBound o r) (g : Forms.Fits r α) (l : Forms.Fits B β) (u : Forms.Fits T δ)
    (O : Object Λ z e) (W : Object Λ z f) (b : limited o B e) (c : limited o B f)
    {b' : Basis (Fin n₀) ℚ (part (π e))} {c' : Basis (Fin n₀) ℚ (part (π f))}
    (v : BasisSize Ω o' (π e) b' N) (v' : BasisSize Ω o' (π f) c' N)
    (rho : Forms.Fits N ρ) (t : Colors (π e) (π f) σ τ) (qs : Forms.Fits (Nat.card S) κ)
    {y : Pair Λ z e f} (sz : Sized w b' c' o' ℓ m k y) (pos : τ (π y.forward) = 0) :
    let C := liftBits s s₀ α β δ (frameBits s₀ n₀ ℓ κ ρ) h
    ∃ j ≤ m, ∃ q : Fraction e f,
      Pieces (Small Λ o C (σ ∘ π)) (Small Λ o C (τ ∘ π)) j q ∧ π y.forward=π q.forward := by
  intro C
  obtain ⟨_,j,len,a₀,h₀,q⟩ := sz
  have r : readFrame v.fixed b' c' ↑a₀ = π y.forward := by
    rw [h₀,Pair.matrix,read_array];rfl
  obtain ⟨x,e₀,e₁⟩ := positive_pieces v v' rho q t qs (by rw [r,pos])
  obtain ⟨z,p₀,t₀⟩ := lift_pieces w p a mu g l u O W b c e₀
  exact ⟨j,len,z,p₀,r.symm.trans (e₁.symm.trans t₀.symm)⟩

def Factored (o : Basis (Fin s) ℚ E) (I : Ideal E) (σ τ : E → S)
    (j k C M : ℕ) (p : Pair Λ z e f) :=
  Cleared Λ z k p.forward p.back ∧ ∃ q : Fraction e f,
    Pieces (Small Λ o C σ) (Small Λ o C τ) j q ∧
    Rounded Λ o I e M ((gap p q).forward-e) ∧ Rounded Λ o I e M ((gap p q).back-e)

end WilliamsSSE.Paper.Corner
end
