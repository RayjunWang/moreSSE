import Paper.CornerExplicitList
import Paper.CornerExplicitBlend
import Paper.CornerExplicitBits

/-!
# A factor list preserving a chosen point and both convex representations
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f z : E} {π : E →+* F} {h m k : ℕ}
variable {I : Ideal E}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

variable [Algebra ℚ F] {s₀ T t₀ δ : ℕ} {o' : Basis (Fin s₀) ℚ F}
  {S : Type} [AddCommGroup S] {σ τ : F → S}
  {n₀ N κ ρ ℓ α β η b₀ : ℕ} {G : Type} [Finite G]

/-- The length includes the terminal factor. The proof reads the given
path as it stands and has no size hypothesis on the initial isomorphism. -/
theorem preserve_point [I.IsTwoSided] [Finite S] (w : Reduction Λ Ω π z h)
    (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (p : SectionSize Λ o o' π T) (a : Forms.Integral Ω.toAddSubgroup o')
    (a₀ : Forms.Integral Λ.toAddSubgroup o) (cv : Cover Λ o H I)
    (mu : Forms.ProductBound o r) (g : Forms.Fits r α) (l : Forms.Fits B β)
    (u : Forms.Fits T δ) (d : Forms.Fits H η)
    (O : Object Λ z e) (W : Object Λ z f) (b : limited o B e) (c : limited o B f)
    {b' : Basis (Fin n₀) ℚ (part (π e))} {c' : Basis (Fin n₀) ℚ (part (π f))}
    (v : BasisSize Ω o' (π e) b' N) (v' : BasisSize Ω o' (π f) c' N)
    (rho : Forms.Fits N ρ) (t : Colors (π e) (π f) σ τ) (qs : Forms.Fits (Nat.card S) κ)
    {y : Pair Λ z e f}
    {U : (Local.Mat n₀)ˣ} (entry : (U : Local.Mat n₀) = (w.down y).matrix b' c')
    (path : Frames.Through ℓ m (Local.uniform (model o' c')) (Local.uniform (model o' b')) U)
    (budget : Forms.Fits m k) (pos : τ (π y.forward) = 0)
    (action : Loop O →* Equiv.Perm G) (ξ : G) (card : Forms.Fits (Nat.card G) b₀) :
    let C := pieceBits s s₀ n₀ α β δ ℓ κ ρ h
    let L := summandBits s h α β η b₀
    ∃ v : Loop O, action v ξ = ξ ∧ InCorner Λ e v.val.forward ∧ InCorner Λ e v.val.back ∧
      ∃ (l : List (Fraction e e)) (q : Fraction e f) (z' : Fraction e e),
        l.length ≤ m ∧ Forms.Fits (l.length+1) (k+1) ∧
        (∀ p ∈ l, Small Λ o C (σ ∘ π) p) ∧ Small Λ o C (τ ∘ π) q ∧
        v.val.forward * y.forward =
          z'.forward * ((l.map fun p => p.forward).prod * q.forward) ∧
        y.back * v.val.back =
          (q.back * (l.reverse.map fun p => p.back).prod) * z'.back ∧
        ConvexLoops Λ o e L (σ ∘ π) z'.forward ∧ ConvexLoops Λ o e L (σ ∘ π) z'.back := by
  intro C L
  obtain ⟨k₀,p₀⟩ := y.clears w.mem
  have sz : Sized w b' c' o' ℓ m k₀ y := ⟨p₀,m,le_rfl,U,entry,path⟩
  obtain ⟨v₀,j,r₁,r₂,d₀,m₀,q₀,z₀,u₀,e₁,e₂,c₁,c₂⟩ :=
    small_factors w i nil p a a₀ cv mu g l u d O W b c v v' rho t qs sz pos action ξ card
  obtain ⟨ls,r',f₁,k₁,k₂,g₁,g₂⟩ := u₀.list
  rw [g₁] at e₁
  rw [g₂] at e₂
  have s : ls.length ≤ m := f₁.le.trans m₀
  exact ⟨v₀,j,in_integral_corner v₀.val.src r₁,in_integral_corner v₀.val.dst r₂,ls,r',z₀,s,
    count_bits budget s,k₁,k₂,e₁,e₂,c₁.loops,c₂.loops⟩

end WilliamsSSE.Paper.Corner
end
