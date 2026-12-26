import Paper.BlockRead

/-!
# One higher block step with the same code at all periods
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

structure Line (A : Mat m m) (B : Mat n n) where
  edge : Fin n ≃ Arcs A
  moves : Moves A B
  code : Code (edgeGraph A) (edgeGraph B)
  raw : Raw A B (source edge) moves
  cycles : ActsOnCycles code moves
  initial : ∀ x i, edge ((code.e x).val i).1 = x.val i
  adj : ∀ i j, B i j = mark ((edge i).2.1 = (edge j).1)

theorem line (A : Mat m m) : ∃ n, ∃ B : Mat n n, Nonempty (Line A B) := by
  let e := (Fintype.equivFin (Arcs A)).symm
  let p := packed (original e)
  let q := canonical (target e) (source e)
  refine ⟨_,_,⟨⟨numbering p,change p q,pivotCode p q,?_,?_,pivot_initial p q,?_⟩⟩⟩
  · rw [source_numbering]
    exact Raw.step p q
  · exact fun _ _ x => pivot_periodic p q x
  intro i j
  rw [← overlap,source_numbering,target_numbering]

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
