import Paper.CornerBudget

/-! # Small representatives using only bounds on the two input orders -/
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

theorem witness [I.IsTwoSided] (O : Object Λ z e) (W : Object Λ z f)
    (w : Reduction Λ Ω π z h) (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (u : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (a : Cover Λ o H I) (l : limited o B e)
    (p : Input Ω (π z) o' d r₀) (u' : Forms.Integral Ω.toAddSubgroup o')
    (t : limited o' L (π e)) (t' : limited o' L (π f))
    (de : finrank ℚ (part (π e)) = n₀) (df : finrank ℚ (part (π f)) = n₀)
    (σ : Loop O →* G) (χ : Pair Λ z e f → G)
    (law : ∀ y u, χ (y.adjust u) = χ y * σ u)
    {α β γ ν : ℕ} (g : Forms.Fits r₀ α) (rho : Forms.Fits L β)
    (d' : Forms.Fits d γ) (g' : Forms.Fits (Nat.card G) ν)
    (x : Pair Λ z e f) :
    let ℓ := allowance s₀ n₀ α β γ
    let N := room s₀ n₀ r₀ L
    ∃ (b : Basis (Fin n₀) ℚ (part (π e))) (c : Basis (Fin n₀) ℚ (part (π f))),
      BasisSize Ω o' (π e) b N ∧ BasisSize Ω o' (π f) c N ∧
      ∃ y, χ y = χ x ∧ ∃ m k, Forms.Fits m (pathBits s₀ n₀ ℓ ν) ∧
        Forms.Fits k (costBits s₀ n₀ ℓ ν h) ∧ Sized w b c o' ℓ m k y := by
  intro ℓ N
  have O' : Object Ω (π z) (π e) :=
    ⟨p.central,w.maps _ O.mem,by rw [← map_mul,O.idemp]⟩
  have f' : π f * π f=π f := by rw [← map_mul,W.idemp]
  obtain ⟨b,y⟩ := basis de O'.idemp O'.mem u' p.product t
  obtain ⟨c,v⟩ := basis df f' (w.maps _ W.mem) u' p.product t'
  obtain ⟨p₀,p₁⟩ := allowances s₀ n₀ g rho d'
  obtain ⟨z,tq,sz⟩ := bounded O W w i nil u m a l O' p y v y.action v.action rfl
    p₀ p₁ σ χ law x
  exact ⟨b,c,y,v,z,tq,_,_,path_bound p₀ g' _ _,cost_bound p₀ g' _ _ _,sz⟩

end WilliamsSSE.Paper.Corner
end
