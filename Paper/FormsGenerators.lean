import Paper.FormsSolver

/-! # Basis elements of the order and their integral span -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms.IntegralAction
open Module Matrix WilliamsSSE.Lattice WilliamsSSE.Order
open WilliamsSSE.Paper.Forms
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
variable {s n g : ℕ} {o : Basis (Fin s) ℚ E} {h : Integral Λ.toAddSubgroup o}

def member (h : Integral Λ.toAddSubgroup o) (i : Fin s) : Λ := ⟨o i,h.1 i⟩

theorem expand_in_order (h : Integral Λ.toAddSubgroup o) (x : Λ) :
    ∃ a : Fin s → ℤ, x = ∑ i, a i • member h i := by
  choose a p using h.2 x.val x.property
  refine ⟨a,?_⟩
  apply Subtype.ext
  change x.val = Λ.subtype (∑ i, a i • member h i)
  rw [map_sum]
  refine (o.sum_repr x.val).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_zsmul,p,Int.cast_smul_eq_zsmul]
  rfl

theorem coefficient (h : Integral Λ.toAddSubgroup o) (i j k : Fin s) :
    ∃ a : ℤ, o.repr (o i * o j) k = a :=
  h.2 _ (Λ.mul_mem (h.1 i) (h.1 j)) k

def structureTable (o : Basis (Fin s) ℚ E) : Tuple (Option (Fin s)) s
  | none => 0
  | some i => Matrix.of fun k j => ⌊o.repr (o i * o j) k⌋

theorem table_spec (h : Integral Λ.toAddSubgroup o) (i j k : Fin s) :
    o.repr (o i * o j) k = (structureTable o (some i) k j : ℚ) := by
  obtain ⟨a,e⟩ := coefficient h i j k
  simp only [structureTable,of_apply,e,Int.floor_intCast]

theorem products (h : Integral Λ.toAddSubgroup o) :
    ProductBound o (entriesBound (structureTable o)) := by
  intro i j k
  rw [table_spec h]
  have r := within (structureTable o) (le_refl _) (some i) k j
  exact_mod_cast r

end WilliamsSSE.Paper.Forms.IntegralAction
end
