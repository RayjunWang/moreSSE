import Paper.FormsThreshold

/-! # Uniformity in the module, including rank zero -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B R : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}
variable {d e : Basis (Fin n) ℚ V} {A U : Matrix (Fin n) (Fin n) ℤ}
  {F G : Endo V}
open Matrix
variable {N K : ℕ} {c : Gauge V}
open WilliamsSSE.Order
variable {E : Type} [Ring E] [Algebra ℚ E] [Fintype ι]
  {o : Basis ι ℚ E} {q : ι → E} {g d₀ : ℕ}
variable {s : ℕ} {y : Basis (Fin s) ℚ E} {c : Fin s → E} {Λ : Subring E}

def Covered (K : ℕ) (X : Tuple ι n) : Prop :=
  (∃ Y A U, Vertex (transition n K 2) Y ∧ Arrow X Y A U) ∧
  ∀ {Y : Tuple ι n} {H : ℕ}, 2 ≤ H → Vertex H X → Vertex H Y →
    ∀ {A U : Square n}, Arrow X Y A U ↔ Walk (transition n K H) X Y A U

theorem covered (t : Perfect E) (h : Integral Λ.toAddSubgroup y) (z : ProductBound y g)
    (ρ : E →ₐ[ℚ] Endo V) (p : Model L (marked y 1 ρ)) (x : Integral L b) :
    Covered (limit s n g) (tuple (marked y 1 ρ) b) := by
  let : FiniteDimensional ℚ V := Module.Finite.of_basis b
  have f : finrank ℚ V = n := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
  have r := order_splits f t ρ h z
  have a := order_action ρ z
  have k := enough f s g
  exact ⟨bounded p r k a x,fun u v w => exact_iff p r k a x (by exact_mod_cast u) v w⟩

theorem semisimple [IsSemisimpleRing E] (h : Integral Λ.toAddSubgroup y) (z : ProductBound y g)
    (ρ : E →ₐ[ℚ] Endo V) (l : ∀ a ∈ Λ, Keeps L (ρ a)) (x : Integral L b) :
    Covered (limit s n g) (tuple (marked y 1 ρ) b) := by
  let : FiniteDimensional ℚ E := Module.Finite.of_basis y
  have m : Model L (marked y 1 ρ) := by
    constructor
    · apply top_unique
      rw [← b.span_eq]
      exact Submodule.span_mono (Set.range_subset_iff.mpr x.1)
    · rintro (_|i)
      · exact l _ Λ.one_mem
      · exact l _ (h.1 i)
  exact covered perfect_of_semisimple h z ρ m x


end WilliamsSSE.Paper.Forms
end
