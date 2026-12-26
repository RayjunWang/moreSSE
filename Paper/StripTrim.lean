import Paper.StripCrop

/-! # Preserving the boundary equations during deletion -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Marks
variable {D : Diagram I A B k} (h : Marks D)

theorem live_left (i : Fin m) : h.active (D.left i) := core_hits (h.left _)
theorem live_right (j : Fin n) : h.active (D.right j) := core_hits (h.right _)

def trim : Diagram (Subtype h.active) A B k where
  level i := D.level i.val
  bound i := D.bound i.val
  left i := ⟨D.left i,h.live_left i⟩
  right i := ⟨D.right i,h.live_right i⟩
  lo := by
    refine ⟨fun i j e => D.lo.inj (congrArg Subtype.val e),D.lo.here,?_⟩
    intro x hx
    obtain ⟨i,e⟩ := D.lo.onto x.val hx
    exact ⟨i,Subtype.ext e⟩
  hi := by
    refine ⟨fun i j e => D.hi.inj (congrArg Subtype.val e),D.hi.here,?_⟩
    intro x hx
    obtain ⟨i,e⟩ := D.hi.onto x.val hx
    exact ⟨i,Subtype.ext e⟩
  R := cropped h.active D.R
  S := cropped h.active D.S
  up := fun _ _ p => D.up p
  down := fun _ _ p => D.down p
  balance := by
    rw [h.keep.mul h.up h.down,h.keep.mul h.down h.up,
      crop_support h.live_left,crop_support h.live_right]
    change cropped h.active (D.R*D.S + supported D.right B) =
      cropped h.active (D.S*D.R + supported D.left A)
    rw [D.balance]

def retained : Marks h.trim where
  tag i := h.tag i.val
  left := h.left
  right := h.right
  next := fun i j e => h.next (i:=i.val) (j:=j.val) e
  count := by
    apply le_trans _ h.count
    have e := sum_image (s:=(univ : Finset (Subtype h.active)))
      (f:=weight h.tag) (g:=Subtype.val) Subtype.val_injective.injOn
    apply e.symm.le.trans
    exact sum_le_sum_of_subset (subset_univ _)
  small := fun i j p => h.small (i:=i.val) (j:=j.val) p

theorem active_all (v : Subtype h.active) : Hits (h.retained.tag v) := v.property

variable [DecidableEq I]
theorem trim_front : h.trim.front = D.front := by
  rw [Diagram.front,Diagram.front,select,select]
  change ((cropped h.active D.R)^k).submatrix h.trim.left h.trim.right = _
  rw [h.keep.pow h.up]
  rfl

theorem trim_rear : h.trim.rear = D.rear := by
  rw [Diagram.rear,Diagram.rear,select,select]
  change ((cropped h.active D.S)^k).submatrix h.trim.right h.trim.left = _
  rw [h.keep.pow h.down]
  rfl

end Marks

end WilliamsSSE.Paper.Strip
end
