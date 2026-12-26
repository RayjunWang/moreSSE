import Paper.BinaryLabels

/-! # The second step restores both alternating points -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration.Binary
open Williams Williams.PositiveDelay Matrix Stationary Periods Orbits
open WilliamsSSE.Signed (Mat)
open scoped Fin.CommRing Fin.NatCast
variable {d : ℕ} [NeZero d]

def result : Moves F F := thenMove complement (clock F 1)

theorem result_raw : Raw F F F result := by
  simpa only [result,Matrix.one_mul] using labelled.join (Raw.tick F)

theorem result_at (x : Point d F) (i : Fin d) :
    (((result d).functor x).val i).2 + (x.val (i+1)).2=1 := by
  change ((turn ((complement d).functor x) ((1:ℤ):Fin d)).val i).2 + _=1
  rw [Int.cast_one]
  exact flips x (i+1)

theorem alternates (x : Exact 2 F) (i : Fin 2) :
    (x.val.val i).2+(x.val.val (i+1)).2=1 := by
  have p : (x.val.val i).2 < 2 := x.val.property i
  have q : (x.val.val (i+1)).2 < 2 := x.val.property (i+1)
  by_contra h
  have e : x.val.val i=x.val.val (i+1) := Prod.ext (Subsingleton.elim _ _) (by omega)
  refine one_ne_zero (x.property 1 (fun j => ?_))
  have a : j=i ∨ j=i+1 := by revert j; fin_cases i <;> decide
  rcases a with rfl|rfl
  · exact e.symm
  rw [show i+1+1=i by fin_cases i <;> decide,e]

theorem restores (x : Exact 2 F) : (result 2).iso.e x=x := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact Prod.ext (Subsingleton.elim _ _)
    (Nat.add_right_cancel ((result_at x.val i).trans (alternates x i).symm))

theorem changes (x : Exact 1 F) : (result 1).iso.e x ≠ x := by
  intro h
  have a := result_at x.val 0
  rw [Subsingleton.elim (0+1:Fin 1) 0] at a
  have b : (((result 1).functor x.val).val 0).2=(x.val.val 0).2 :=
    congrArg (fun y => (y.val.val 0).2) h
  omega

end WilliamsSSE.Paper.Decoration.Binary
end
