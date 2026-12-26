import Paper.CornerSelect

/-! # A single finite set, independent of the target group -/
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

def Controlled (q : Loop O →* M) (D : Set M) (k : ℕ) (u : Loop O) :=
  (q u = 1 ∨ q u ∈ D) ∧ Cleared Λ z k u.val.forward u.val.back

omit [Algebra ℚ E] in
theorem selection (q : Loop O →* M) (D : Set M) [Finite D] (S : Set (Loop O)) [Finite S]
    (g : ∀ s ∈ S, Controlled q D k s)
    (t : ∀ x ∈ D, ∃ v, q v = x ∧ Cleared Λ z k v.val.forward v.val.back) :
    ∃ T : Set (Loop O), Finite T ∧ Nat.card T ≤ Nat.card S + Nat.card D ∧
      S ⊆ T ∧ (∀ x ∈ D, ∃ v ∈ T, q v=x) ∧ ∀ u ∈ T, Controlled q D k u := by
  choose a b c using fun x : D => t x.val x.property
  let f : S ⊕ D → Loop O := Sum.elim Subtype.val a
  let T := Set.range f
  let y : S ⊕ D → T := fun x => ⟨f x,x,rfl⟩
  have e : Function.Surjective y := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let _ := Finite.of_surjective y e
  refine ⟨T,inferInstance,(Nat.card_le_card_of_surjective _ e).trans (Nat.card_sum).le,
    fun u h => ⟨.inl ⟨u,h⟩,rfl⟩,fun x h => ⟨_,⟨.inr ⟨x,h⟩,rfl⟩,b ⟨x,h⟩⟩,?_⟩
  rintro _ ⟨u|v,rfl⟩
  · exact g _ u.property
  exact ⟨.inr ((b v).symm ▸ v.property),c v⟩

def All (T : Set (Loop O)) := ∀ {G : Type} [Group G] [Finite G] (σ : Loop O →* G) (u : Loop O),
  σ u ∈ Submonoid.closure (σ '' T)

theorem cover_all (u : Forms.Integral Λ.toAddSubgroup o)
    (w : Reduction Λ Ω π z h) (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (l : Layers S I h) (s : S ⊆ T)
    (q : Loop O' →* M) (f : Function.Injective q)
    (b : ∀ v, q v ∈ Submonoid.closure D)
    (p : ∀ x ∈ D, ∃ t ∈ T, q (w.drop O O' t) = x) : All T := by
  intro G _ _ σ v
  exact joint u w i nil l s q f b p σ v

end WilliamsSSE.Paper.Corner
end
