import Paper.BlockOrigin

/-!
# The forward block code reads every letter from the stated starting time
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

structure Expansion (A : Mat m m) (B : Mat n n) (l : ℕ) where
  labels : Catalogue A B l
  moves : Moves A B
  code : Code (edgeGraph A) (edgeGraph B)
  raw : Raw A B labels.origin moves
  cycles : ActsOnCycles code moves
  window : ∀ x i a, a < l → labels.word ((code.e x).val i).1 a = x.val (i+a)

def Line.expand (s : Line A B) : Expansion A B 1 where
  labels := s.single
  moves := s.moves
  code := s.code
  raw := s.raw
  cycles := s.cycles
  window x i a h := by
    rw [show a = 0 by omega, Nat.cast_zero, add_zero]
    exact s.initial x i

theorem Expansion.next_window (w : Expansion A B l) (s : Line B C)
    (x : (edgeGraph A).X) (i : ℤ) (a : ℕ) (ha : a < l+1) :
    (w.labels.next s).word (((w.code.comp s.code).e x).val i).1 a = x.val (i+a) := by
  change w.labels.extend (s.edge ((s.code.e (w.code.e x)).val i).1) a = _
  rw [s.initial]
  cases a with
  | zero => exact w.window x i 0 w.labels.positive
  | succ a =>
    change w.labels.word ((w.code.e x).val i).2.1 a = _
    have h : ((w.code.e x).val i).2.1 = ((w.code.e x).val (i+1)).1 :=
      (w.code.e x).property i
    rw [h,w.window x (i+1) a (by omega)]
    have e : i + 1 + (a:ℤ) = i + ((a+1 : ℕ):ℤ) := by omega
    exact congrArg x.val e

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
