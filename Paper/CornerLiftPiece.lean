import Paper.CornerCost

/-! # Two-sided lifts of positive factors with explicit height bounds -/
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

def liftBits (s s₀ α β δ ℓ h : ℕ) :=
  seriesBits s α β (projectBits s s₀ α β δ ℓ) (h-1)

theorem lift_piece (w : Reduction Λ Ω π z h)
    (p : SectionSize Λ o o' π T) (a : Forms.Integral Ω.toAddSubgroup o')
    (m : Forms.ProductBound o r) (g : Forms.Fits r α) (l : Forms.Fits B β) (u : Forms.Fits T δ)
    (O : Object Λ z e) (W : Object Λ z f) (b : limited o B e) (c : limited o B f)
    {q : Fraction (π e) (π f)} (d : Small Ω o' ℓ τ q) :
    ∃ v : Fraction e f, Small Λ o (liftBits s s₀ α β δ ℓ h) (τ ∘ π) v ∧ π v.forward=q.forward := by
  obtain ⟨x,i,tx,xs⟩ := preimage_arrow p a m g l u O W b c q.src d.2.1
  obtain ⟨y,j,ty,ys⟩ := preimage_arrow p a m g l u W O c b q.dst d.2.2
  obtain ⟨r,t⟩ := w.back O W i j (by rw [map_mul,tx,ty,q.left]) (by rw [map_mul,ty,tx,q.right])
  have q₀ := correction_den m g i j (Den.single W.mem c l) xs ys (h-1)
  have le : projectBits s s₀ α β δ ℓ ≤ liftBits s s₀ α β δ ℓ h := Nat.le_add_right _ _
  refine ⟨⟨x,_,i,in_corner i j _,r,t,⟨0,Subring.mem_top _⟩,⟨0,Subring.mem_top _⟩⟩,
    ⟨?_,xs.mono le le,q₀⟩,tx⟩
  change τ (π x)=0
  rw [tx,d.1]

end WilliamsSSE.Paper.Corner
end
