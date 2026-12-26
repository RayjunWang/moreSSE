import Paper.BlockAppend

/-!
# The longer words are complete and their overlap is precisely edge adjacency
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

theorem extend_covers (x : Stream A) (h : Legal (l+1) x) :
    ∃ e : Arcs B, ∀ i, i < l+1 → w.extend e i = x i := by
  have a := w.positive
  obtain ⟨i,u⟩ := w.covers x (fun j hj => h j (by omega))
  obtain ⟨j,v⟩ := w.covers (fun k => x (k+1)) (fun k hk => h (k+1) (by omega))
  have t : Overlap l (w.word i) (w.word j) := by
    constructor
    · rw [u 0 a,v 0 a]
      exact h 0 (by omega)
    · intro k hk
      rw [u _ hk,v _ (by omega)]
  have e : 0 < B i j := by rw [w.adj]; simp [mark,t]
  refine ⟨⟨i,j,⟨0,e⟩⟩,?_⟩
  rintro (_|k) hk
  · exact u 0 a
  · exact v k (by omega)

theorem extend_overlap (e f : Arcs B) :
    Overlap (l+1) (w.extend e) (w.extend f) ↔ e.2.1 = f.1 := by
  constructor
  · intro h
    apply w.unique
    intro k hk
    rw [← w.first f _ hk]
    exact h.2 k (by omega)
  intro h
  constructor
  · change (w.word e.1 0).2.1 = (w.word f.1 0).1
    rw [← h]
    exact (w.consecutive e).1
  · intro k hk
    rw [w.first f _ (by omega)]
    change w.word e.2.1 k = w.word f.1 k
    rw [h]

def next (s : Line B C) : Catalogue A C (l+1) where
  positive := Nat.succ_pos _
  word i := w.extend (s.edge i)
  legal _ := w.valid _
  unique _ _ h := s.edge.injective (w.extend_injective _ _ h)
  covers x h := by
    obtain ⟨e,u⟩ := w.extend_covers x h
    exact ⟨s.edge.symm e, by rw [s.edge.apply_symm_apply]; exact u⟩
  adj i j := by rw [s.adj,w.extend_overlap]

end Catalogue

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
