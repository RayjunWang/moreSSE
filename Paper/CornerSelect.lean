import Paper.CornerImages

/-! # Choosing one lift per generator and retaining all finite images -/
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
variable {G M : Type} [Group G] [Finite G] [Monoid M]
  {A : Subgroup G} {S T : Set (Loop O)} {O' : Object Ω (π z) (π e)} {D : Set M}

def finite_group (L : Submonoid G) : Subgroup G where
  __ := L
  inv_mem' := by
    intro x h
    have w : x^(Nat.card G-1) = x⁻¹ := by
      apply mul_right_cancel (b:=x)
      rw [← pow_succ,Nat.sub_add_cancel Nat.card_pos,pow_card_eq_one',inv_mul_cancel]
    exact w ▸ L.pow_mem h _

omit [Finite G] [Algebra ℚ E] in
theorem follow (q : Loop O' →* M) (w : Loop O →* Loop O') (σ : Loop O →* G)
    (p : ∀ x ∈ D, ∃ u : Loop O, q (w u)=x ∧ σ u ∈ A) {x : M}
    (l : x ∈ Submonoid.closure D) : ∃ u, q (w u)=x ∧ σ u ∈ A := by
  induction l using Submonoid.closure_induction with
  | mem x h => exact p x h
  | one => exact ⟨1,by simp,by simp⟩
  | mul _ _ _ _ i j =>
    obtain ⟨u,rfl,a⟩ := i
    obtain ⟨v,rfl,b⟩ := j
    exact ⟨u*v,by simp,by rw [map_mul];exact A.mul_mem a b⟩

theorem joint (u : Forms.Integral Λ.toAddSubgroup o)
    (w : Reduction Λ Ω π z h) (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (l : Layers S I h) (s : S ⊆ T)
    (q : Loop O' →* M) (f : Function.Injective q)
    (b : ∀ v, q v ∈ Submonoid.closure D)
    (p : ∀ x ∈ D, ∃ t ∈ T, q (w.drop O O' t) = x)
    (σ : Loop O →* G) (v : Loop O) :
    σ v ∈ Submonoid.closure (σ '' T) := by
  let A := finite_group (Submonoid.closure (σ '' T))
  have a (t : Loop O) (k : t ∈ T) : σ t ∈ A := Submonoid.subset_closure ⟨_,k,rfl⟩
  refine full_image (O':=O') (A:=A) u w i nil l σ (fun y r => a y (s r)) ?_ v
  intro y
  have c (x : M) (d : x ∈ D) : ∃ t, q (w.drop O O' t) = x ∧ σ t ∈ A := by
    obtain ⟨t,r,z⟩ := p _ d
    exact ⟨_,z,a _ r⟩
  obtain ⟨t,r,z⟩ := follow q _ σ c (b y)
  exact ⟨_,f r,z⟩

end WilliamsSSE.Paper.Corner
end
