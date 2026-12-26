import Paper.CornerFinite

/-! # Lifting the computed quotient generators with explicit cardinality and clock bounds -/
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

def listSet {A : Type} (l : List A) := {x | x ∈ l}

theorem listBound {A : Type} (l : List A) :
    Finite (listSet l) ∧ Nat.card (listSet l) ≤ l.length := by
  let f : Fin l.length → listSet l := fun i => ⟨l.get i,List.get_mem _ _⟩
  have q : Function.Surjective f := by
    intro y
    obtain ⟨i,h⟩ := List.mem_iff_get.mp y.property
    exact ⟨_,Subtype.ext h⟩
  let _ := Finite.of_surjective f q
  exact ⟨inferInstance,(Nat.card_le_card_of_surjective _ q).trans (Nat.card_fin _).le⟩

theorem all_images [I.IsTwoSided] (O : Object Λ z e)
    (w : Reduction Λ Ω π z h) (i : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥)
    (u : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (a : Cover Λ o H I) (l : limited o B e)
    (O' : Object Ω (π z) (π e)) (p : Input Ω (π z) o' d r₀)
    (v : BasisSize Ω o' (π e) b N) (j : Forms.Vertex L (model o' b))
    (eq : M = Local.total n₀ (Forms.limit s₀ n₀ r₀) d L)
    (hm : Forms.Fits M ℓ) (t : Forms.Fits d ℓ) :
    let g := Local.links (Local.coeff o' (π z)) d n₀ M
    ∃ T : Set (Loop O), Finite T ∧ Nat.card T ≤ (2*cap s r B H h+1)^s + g.length ∧ All T ∧
      ∀ x ∈ T, Controlled ((projection O' b).comp (w.drop O O'))
        (listSet (generators g (model o' b))) (2*h*time s₀ n₀ M ℓ) x := by
  intro g
  let X := model o' b
  let D := listSet (generators g X)
  have r₁ : L ≤ M := by rw [eq];unfold Local.total Local.width Local.envelope;omega
  have r₂ := Local.vertex r₁ j
  obtain ⟨p₁,p₂⟩ := listBound (generators g X)
  let _ : Finite D := p₁
  have b' (v₀ : Loop O') : projection O' b v₀ ∈ Submonoid.closure D := by
    change projection O' b v₀ ∈ generated g X
    rw [Routes.span (Local.reversible ..)]
    have y := v₀.val.iso v.toData v.toData p.integral p.central
    obtain rfl := eq
    exact ⟨_,Local.trail ((Local.cleared (p.captured v.toData) j j).mp y)⟩
  have l' (A : Local.Mat n₀) (hA : A ∈ D) :
      ∃ v₀ : Loop O', projection O' b v₀ = A ∧ Cleared Ω (π z) (time s₀ n₀ M ℓ)
        v₀.val.forward v₀.val.back := by
    obtain ⟨v₀,f,q⟩ := loops v p.integral p.central hm t r₂ hA
    exact ⟨⟨v₀⟩,f,q⟩
  obtain ⟨T,y,f,c,o⟩ := choose_all (D:=D) O w i nil u m a l (projection O' b) (faithful ..) b' l'
  have bound : Nat.card D ≤ g.length := p₂.trans (List.length_filterMap_le _ _)
  exact ⟨T,y,f.trans (Nat.add_le_add_left bound _),c,o⟩

end WilliamsSSE.Paper.Corner
end
