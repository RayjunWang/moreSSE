import Paper.ReturnFamily

/-!
# The affine cocycle for matched components
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ReturnLabels
open WilliamsSSE.Signed (Mat)
open Stationary

variable {I J K : Type} {X : Data I} {Y : Data J} {Z : Data K}

theorem pull_comp (a : Matching X Y) (b : Matching Y Z) (z : Z.Label) :
    pull (a.next b) z = pull a (pull b z) := by
  funext i
  exact along_comp (a.arrows i) (b.arrows (a.perm i))
    (a.equal i) (b.equal (a.perm i)) (z (b.perm (a.perm i)))

theorem cocycle (a : Matching X Y) (b : Matching Y Z) :
    beta (a.next b) = beta a + pull a (beta b) := by
  funext i
  exact value_comp (a.arrows i) (b.arrows (a.perm i)) (a.equal i)

def translate (a : Matching X Y) : Y.Label ≃ X.Label where
  toFun z := beta a + pull a z
  invFun z := (pull a).symm (z - beta a)
  left_inv z := by simp
  right_inv z := by simp

theorem linear_part (a : Matching X Y) (z w : Y.Label) :
    translate a z - translate a w = pull a (z - w) := by
  change (beta a + pull a z) - (beta a + pull a w) = _
  rw [map_sub,add_sub_add_left_eq_sub]

theorem translate_comp (a : Matching X Y) (b : Matching Y Z) (z : Z.Label) :
    translate (a.next b) z = translate a (translate b z) := by
  change beta (a.next b) + pull (a.next b) z = beta a + pull a (beta b + pull b z)
  rw [cocycle,pull_comp,map_add,add_assoc]

end WilliamsSSE.Paper.ReturnLabels
end
