import Paper.BilateralFactor

/-!
# Slide the grouping of an alternating path by one half-edge
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open scoped Classical
variable {I J K : Type}
variable [Fintype I] [Fintype J]

variable (R : Matrix I J ℕ) (S : Matrix J I ℕ)

def slide (x : (twoStep R S).X) : (twoStep S R).X :=
  ⟨fun i => ⟨((x.val i).val.2,(x.val (i+1)).val.1),x.property i⟩,
    fun i => (x.val (i+1)).property⟩

def unslide (y : (twoStep S R).X) : (twoStep R S).X :=
  ⟨fun i => ⟨((y.val (i-1)).val.2,(y.val i).val.1),by
    simpa only [twoStep,sub_add_cancel] using y.property (i-1)⟩,fun i => by
    change (y.val i).val.1.2.1 = (y.val (i+1-1)).val.2.1
    rw [add_sub_cancel_right]
    exact (y.val i).property⟩

theorem cancel_slide (x : (twoStep R S).X) : unslide R S (slide R S x) = x := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun k => (x.val k).val.1) (sub_add_cancel i 1)
  · rfl

theorem slide_cancel (y : (twoStep S R).X) : slide R S (unslide R S y) = y := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact congrArg (fun k => (y.val k).val.2) (add_sub_cancel_right i 1)

theorem slide_shift (x : (twoStep R S).X) (k : ℤ) :
    slide R S (shift x k) = shift (slide R S x) k := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact Prod.ext rfl (congrArg (fun j => (x.val j).val.1) (add_assoc k i 1).symm)

end WilliamsSSE.Paper.Conjugacy
end
