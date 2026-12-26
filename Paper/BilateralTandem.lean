import Paper.BilateralNext
import Paper.BilateralLetter

/-!
# Split the two alphabets together to shorten the inverse
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {G H K : Graph} {m n a b : ℕ}

variable (C : Code G H) (f : G.V → Option H.V)

def tandem : Code (split G f) (split H id) :=
  ((lift G f).inv.comp C).comp (lift H id)

theorem tandem_forward
    (h : ∀ (x : G.X) (i : ℤ), f (x.val i) = some ((C.e x).val i)) :
    (tandem C f).Reads 0 0 := by
  intro x y w
  apply Subtype.ext
  apply Prod.ext
  · apply Option.some.inj
    exact (h (project G f x) 0).symm.trans
      ((congrArg (fun p : (split G f).V => f p.val.1) w.zero).trans
        (h (project G f y) 0))
  · apply Option.some.inj
    exact (h (project G f x) (0+1)).symm.trans
      ((x.property 0).2.trans
        ((congrArg (fun p : (split G f).V => p.val.2) w.zero).trans
          ((y.property 0).2.symm.trans (h (project G f y) (0+1)))))

theorem tandem_backward
    (h : ∀ (x : G.X) (i : ℤ), f (x.val i) = some ((C.e x).val i))
    (t : C.inv.Reads m (n+1)) : (tandem C f).inv.Reads m n := by
  have eq (x : (split H id).X) :
      f ((C.e.symm (project H id x)).val (0+1)) = some ((x.val 0).val.2) := by
    rw [h, Equiv.apply_symm_apply]
    exact congrArg some (x.property 0).2
  intro x y w
  apply Subtype.ext
  apply Prod.ext
  · exact t _ _ (window_project w)
  · exact (eq x).trans ((congrArg (fun p : (split H id).V => some p.val.2)
      w.zero).trans (eq y).symm)

end WilliamsSSE.Paper.Conjugacy
end
