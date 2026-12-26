import Paper.BilateralMotion
import Paper.Delayed

/-!
# Time correction on the paths realizing a decorated word
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Paper.Decoration
variable {m n r d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {U : Mat m n} {u : Moves A B} {v : Moves B C}

def timeCode (G : Graph) (t : ℤ) : Code G G where
  e := {
    toFun x := shift x t
    invFun x := shift x (-t)
    left_inv x := by change shift (shift x t) (-t) = x; rw [← shift_add,add_neg_cancel,shift_zero]
    right_inv x := by change shift (shift x (-t)) t = x; rw [← shift_add,neg_add_cancel,shift_zero] }
  time x k := by
    change shift (shift x k) t = shift (shift x t) k
    rw [← shift_add,add_comm,shift_add]

theorem delayed_action {a : ℕ} (w : Delayed A B a U u) :
    ∃ (F : Code (edgeGraph A) (edgeGraph B)) (n : ℕ),
      F.Reads a n ∧ F.inv.Reads n a ∧ ActsOnCycles F u := by
  obtain ⟨F,k,h,g,c⟩ := raw_action w
  let T := timeCode (edgeGraph B) (-(a : ℤ))
  have fwd : T.Reads a 0 := by
    intro x y r
    change (shift x (-↑a)).val 0 = (shift y (-↑a)).val 0
    rw [shift_at,shift_at]
    exact r _ le_rfl (by omega)
  have back : T.inv.Reads 0 a := by
    intro x y r
    change (shift x (- -↑a)).val 0 = (shift y (- -↑a)).val 0
    rw [neg_neg,shift_at,shift_at]
    exact r _ (by omega) le_rfl
  refine ⟨F.comp T,k,?_,?_,?_⟩
  · simpa only [Nat.zero_add,Nat.add_zero] using h.compose fwd
  · have r : (F.comp T).inv = T.inv.comp F.inv := rfl
    rw [r]
    simpa only [Nat.zero_add,Nat.add_zero] using back.compose g
  · intro d hd x
    change shift (F.e (periodicPath x)) (-↑a) = _
    rw [c,then_apply,clock_apply,periodic_turn,← shift_add,add_neg_cancel,shift_zero]

end WilliamsSSE.Paper.Conjugacy
end
