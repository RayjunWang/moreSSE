import Paper.CornerCompression

/-! # A simultaneous bound for the localized representative of any realizable finite character -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s : ℕ} {o : Module.Basis (Fin s) ℚ E}
open Module WilliamsSSE.Lattice
variable {K : Submodule ℚ E} {H B r : ℕ}
variable {G : Type} [Group G] [Finite G]
  {A : Subgroup G} {S T : Set (Loop O)} {O' : Object Ω (π z) (π e)}
open WilliamsSSE.Paper.Routes
variable [Algebra ℚ F] {d ℓ N L M d₀ r₀ s₀ n₀ : ℕ}
  {o' : Basis (Fin s₀) ℚ F} {b : Basis (Fin n₀) ℚ (part (π e))}
variable {c : Basis (Fin n₀) ℚ (part (π f))}

theorem bounded [I.IsTwoSided] (O : Object Λ z e) (W : Object Λ z f)
    (w : Reduction Λ Ω π z h) (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (u : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (a : Cover Λ o H I) (l : limited o B e)
    (O' : Object Ω (π z) (π e)) (p : Input Ω (π z) o' d r₀)
    (v : BasisSize Ω o' (π e) b N) (v' : BasisSize Ω o' (π f) c N)
    (j : Forms.Vertex L (model o' b)) (j' : Forms.Vertex L (model o' c))
    (eq : M = Local.total n₀ (Forms.limit s₀ n₀ r₀) d L)
    (hm : Forms.Fits M ℓ) (t : Forms.Fits d ℓ)
    (σ : Loop O →* G) (χ : Pair Λ z e f → G)
    (law : ∀ y u, χ (y.adjust u) = χ y * σ u)
    (x : Pair Λ z e f) :
    ∃ y, χ y = χ x ∧ Sized w b c o' ℓ
      (Local.budget (Forms.tuples s₀ n₀ M).length (Nat.card G))
      ((Nat.card G+1)*(2*h*time s₀ n₀ M ℓ)) y := by
  obtain ⟨T,_,_,allT,kT⟩ := all_images O w i nil u m a l O' p v j eq hm t
  obtain ⟨y,g,h⟩ := seed w O W p v v' j j' eq hm t x
  obtain ⟨r,k⟩ := y.exists_adjustment O x
  have t₀ : L ≤ M := by rw [eq];unfold Local.total Local.width Local.envelope;omega
  obtain ⟨r',q,h'⟩ := preserve w O' σ r allT hm t (Local.vertex t₀ j') (Local.vertex t₀ j)
    _ rfl y g h kT
  exact ⟨y.adjust r',by rw [law,q,← law,k],h'⟩

end WilliamsSSE.Paper.Corner
end
