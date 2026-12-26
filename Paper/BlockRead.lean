import Paper.BlockPacking

/-!
# An incidence pivot records the current letter at its initial vertex
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

variable {e : Fin n ≃ Arcs A} (p : Packing A (source e) (target e))

theorem source_numbering : source (numbering p) = source e := by
  ext i j
  obtain ⟨x,rfl⟩ := (numbering p).symm.surjective j
  change mark (i = (numbering p (middleIndex p x)).1) = mark (i = (e (middleIndex p x)).1)
  rw [numbered,source_mid]

theorem target_numbering : target (numbering p) = target e := by
  ext i j
  obtain ⟨x,rfl⟩ := (numbering p).symm.surjective i
  change mark ((numbering p (middleIndex p x)).2.1 = j) = mark ((e (middleIndex p x)).2.1 = j)
  rw [numbered,target_mid]

theorem pivot_initial (q : Packing B (target e) (source e))
    (x : (edgeGraph A).X) (i : ℤ) :
    numbering p (((pivotCode p q).e x).val i).1 = x.val i := by
  let u := slide (source e) (target e) ((halvesCode p).e x)
  have h := (halvesCode q).e.apply_symm_apply u
  have t := congrArg (fun y => ((y.val i).val.1).1) h
  change (((pivotCode p q).e x).val i).1 = middleIndex p (x.val i) at t
  rw [t]
  exact numbered p (x.val i)

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
