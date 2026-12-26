import Paper.BilateralSlide
import Paper.BilateralParse

/-!
# An elementary matrix factorization gives a two-sided conjugacy
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {I J K : Type}
variable [Fintype I] [Fintype J]

theorem two_step (R : Matrix I J ℕ) (S : Matrix J I ℕ) :
    BlockEquivalent (twoStep R S) (twoStep S R) := by
  let C : Code (twoStep R S) (twoStep S R) :=
    ⟨⟨slide R S,unslide R S,cancel_slide R S,slide_cancel R S⟩,slide_shift R S⟩
  refine ⟨C,⟨0,1,?_⟩,⟨1,0,?_⟩⟩
  · intro x y w
    exact Subtype.ext (Prod.ext
      (congrArg (fun p : PairArc R S => p.val.2) w.zero)
      (congrArg (fun p : PairArc R S => p.val.1) (w (0+1) (by omega) (by omega))))
  · intro x y w
    exact Subtype.ext (Prod.ext
      (congrArg (fun p : PairArc S R => p.val.2) (w (0-1) (by omega) (by omega)))
      (congrArg (fun p : PairArc S R => p.val.1) w.zero))

theorem along {A : Matrix I I ℕ} {B : Matrix J J ℕ}
    (e : Williams.Subdivision.SSE A B) : BlockEquivalent (edgeGraph A) (edgeGraph B) := by
  induction e with
  | same => exact .refl _
  | pair R S => exact (parsed R S).trans ((two_step R S).trans (parsed S R).symm)
  | join _ _ h k => exact h.trans k

end WilliamsSSE.Paper.Conjugacy
end
