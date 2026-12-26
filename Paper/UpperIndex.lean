import Paper.UpperRaw

/-! # Pulling displayed and preserved matrices back to an arbitrary numbering -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}
open Matrix Finset
variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype K] {e : I ↪ ℕ} {d : J ↪ ℕ}
  {A : Matrix I I R} {B : Matrix J J R} {C : Matrix I J R}

theorem indexing (r : I ≃ J) (e : I ↪ ℕ) (y : J → R) :
    fill (r.symm.toEmbedding.trans e) y = fill e (y ∘ r) := by
  classical
  apply fill_eq
  · funext i
    have t := fill_named y (r.symm.toEmbedding.trans e) (r i)
    simpa using t
  intro i h
  exact fill_other _ (fun j => h (r.symm j))

omit [DecidableEq J] in
theorem index_rows (r : I ≃ J)
    (t : ∀ f, project z f ∘ e = B.submatrix r r *ᵥ (f ∘ e)) (f : Vec R) :
    project z f ∘ (r.symm.toEmbedding.trans e) = B *ᵥ (f ∘ (r.symm.toEmbedding.trans e)) := by
  have a := t f
  rw [submatrix_mulVec_equiv] at a
  funext i
  have q := congrFun a (r.symm i)
  rw [Function.comp_apply,Function.comp_apply,r.apply_symm_apply] at q
  exact q

omit [DecidableEq J] in
theorem index_display (r : I ≃ J) (h : Displays e z (B.submatrix r r)) :
    Displays (r.symm.toEmbedding.trans e) z B := by
  refine ⟨index_rows r h.named,?_⟩
  intro i t f
  apply h.other
  intro j
  simpa using t (r j)

theorem index_preserves (r : I ≃ J) (h : Preserves e z (B.submatrix r r)) :
    Preserves (r.symm.toEmbedding.trans e) z B := by
  refine ⟨index_rows r h.rows,?_⟩
  intro x
  rw [indexing,h.columns,indexing,submatrix_mulVec_equiv,Function.comp_assoc,
    Equiv.self_comp_symm,Function.comp_id]

end WilliamsSSE.Paper.Upper
end
