import Paper.CornerSpan

/-! # Small generators of an order lattice intersected with a rational subspace -/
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

def lattice (Λ : Subring E) (K : Submodule ℚ E) :=
  Λ.toAddSubgroup.comap K.subtype.toAddMonoidHom

def subset (Λ : Subring E) (o : Basis (Fin s) ℚ E) (H : ℕ) (K : Submodule ℚ E) :=
  {x | x ∈ K ∧ x ∈ Λ ∧ limited o H x}

def count (o : Basis (Fin s) ℚ E) (K : Submodule ℚ E) (i : Fin s) :=
  (o.coord i).comp K.subtype

theorem max_exists (o : Basis (Fin s) ℚ E) (K : Submodule ℚ E) : ∃ a, Peak a (count o K) := by
  apply peak
  intro x h
  apply Subtype.ext
  apply o.repr.injective
  ext i
  exact (show o.repr x.val i=0 from h i).trans (by simp)

theorem spans (g : K ≤ Submodule.span ℚ (subset Λ o H K))
    {a : Gauge K} (t : Peak a (count o K)) :
    short (lattice Λ K) a H = ⊤ := by
  let W := short (lattice Λ K) a H
  have v : Submodule.span ℚ (subset Λ o H K) ≤ W.map K.subtype := by
    apply Submodule.span_le.mpr
    rintro x ⟨u,p,r⟩
    exact ⟨⟨x,u⟩,member p (t.le (by positivity) r),rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,p,e⟩ := v (g x.property)
  rw [← show y=x from Subtype.ext e]
  exact p

end WilliamsSSE.Paper.Corner
end
