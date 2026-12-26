import Paper.BlockRecoding

/-!
# A decorated expansion at every positive length
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

def Expansion.extend (w : Expansion A B l) (s : Line B C) : Expansion A C (l+1) where
  labels := w.labels.next s
  moves := thenMove w.moves s.moves
  code := w.code.comp s.code
  raw := by rw [Catalogue.origin_next]; exact w.raw.join s.raw
  cycles := w.cycles.compose s.cycles
  window := w.next_window s

theorem expand (A : Mat m m) (t : 0 < l) :
    ∃ n, ∃ B : Mat n n, Nonempty (Expansion A B l) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases h : l = 0
    · subst l
      obtain ⟨n,B,⟨s⟩⟩ := line A
      exact ⟨n,B,⟨s.expand⟩⟩
    obtain ⟨n,B,⟨w⟩⟩ := ih (Nat.pos_of_ne_zero h)
    obtain ⟨k,C,⟨s⟩⟩ := line B
    exact ⟨k,C,⟨w.extend s⟩⟩

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
