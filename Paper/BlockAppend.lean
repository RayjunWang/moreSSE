import Paper.BlockCatalogue

/-!
# The two ends of an edge give the prefix and the suffix of one longer word
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

namespace Catalogue
variable (w : Catalogue A B l)

def extend (e : Arcs B) : Stream A
  | 0 => w.word e.1 0
  | i+1 => w.word e.2.1 i

theorem consecutive (e : Arcs B) : Overlap l (w.word e.1) (w.word e.2.1) := by
  apply mark_pos
  rw [← w.adj]
  exact Nat.zero_lt_of_lt e.2.2.isLt

theorem first (e : Arcs B) (i : ℕ) (h : i < l) :
    w.extend e i = w.word e.1 i := by
  cases i with
  | zero => rfl
  | succ i => exact ((w.consecutive e).2 i h).symm

theorem valid (e : Arcs B) : Legal (l+1) (w.extend e) := by
  rintro (_|i) h
  · exact (w.consecutive e).1
  · exact w.legal e.2.1 i (by omega)

theorem edge_unique {e f : Arcs B} (h : e.1 = f.1) (k : e.2.1 = f.2.1)
    (w : Catalogue A B l) : e = f := by
  obtain ⟨i,j,a⟩ := e
  obtain ⟨i',j',b⟩ := f
  change i = i' at h
  change j = j' at k
  subst i' j'
  have q : B i j ≤ 1 := by rw [w.adj]; unfold mark; split <;> omega
  have e : a = b := Fin.ext (by omega)
  rw [e]

theorem extend_injective (e f : Arcs B)
    (h : ∀ a, a < l+1 → w.extend e a = w.extend f a) : e = f := by
  apply edge_unique _ _ w
  · apply w.unique
    intro a ha
    rw [← w.first e _ ha,← w.first f _ ha]
    exact h _ (by omega)
  · exact w.unique _ _ (fun a ha => h (a+1) (by omega))

end Catalogue

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
