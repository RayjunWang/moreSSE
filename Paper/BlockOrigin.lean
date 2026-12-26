import Paper.BlockOverlap

/-!
# Composing source incidences preserves the first vertex
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

namespace Catalogue

theorem origin_next (w : Catalogue A B l) (s : Line B C) :
    (w.next s).origin = w.origin * source s.edge := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (s.edge j).1 (Finset.mem_univ _)]
  · change mark (i = (w.word (s.edge j).1 0).1) =
      mark (i = (w.word (s.edge j).1 0).1) * mark ((s.edge j).1 = (s.edge j).1)
    simp [mark]
  · intro b _ hb
    simp [source, mark, hb]

end Catalogue

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
