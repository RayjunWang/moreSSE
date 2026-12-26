import Paper.StripTags

/-! # Annotations by the two boundaries -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}


def cost (A : Mat m m) (B : Mat n n) (k : ℕ) := budget A k + budget B k

def weight (f : I → Tag) (i : I) := if Core (f i) then 1 else 0

structure Marks (D : Diagram I A B k) where
  tag : I → Tag
  left : ∀ j, Core (tag (D.left j))
  right : ∀ j, Core (tag (D.right j))
  next : ∀ ⦃i j⦄, 0 < (D.R+D.S) i j → Link (tag i) (tag j)
  count : ∑ i, weight tag i ≤ cost A B k
  small : ∀ ⦃i j⦄, Paid (tag i) (tag j) → D.R i j ≤ cost A B k ∧ D.S i j ≤ cost A B k

namespace Diagram
variable [DecidableEq I] (D : Diagram I A B k)

def labels (v : I) : Tag :=
  ({b | if b then D.flip.seen v else D.seen v},
   {b | if b then D.flip.sent v else D.sent v})

theorem paid_iff (i j : I) :
    Paid (D.labels i) (D.labels j) ↔
      D.seen i ∧ D.sent j ∨ D.flip.seen i ∧ D.flip.sent j := by
  simp [Paid,labels,Bool.exists_bool]

def marks : Marks D where
  tag := D.labels
  left i := (D.paid_iff _ _).mpr (.inl ⟨D.seen_at i,D.sent_at i⟩)
  right i := (D.paid_iff _ _).mpr (.inr ⟨D.flip.seen_at i,D.flip.sent_at i⟩)
  next := by
    intro i j e
    have p : 0 < (D.flip.R+D.flip.S) i j := by
      change 0 < (D.S+D.R) i j
      rwa [add_comm]
    constructor
    · rintro (_|_) h
      · exact D.seen_next h e
      · exact D.flip.seen_next h p
    · rintro (_|_) h
      · exact D.sent_next h e
      · exact D.flip.sent_next h p
  count := by
    apply le_trans _ (Nat.add_le_add D.vertex_bound D.flip.vertex_bound)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    simp only [weight,Core,paid_iff]
    split_ifs <;> first | omega | tauto
  small := by
    intro i j p
    unfold cost
    rcases (D.paid_iff i j).mp p with ⟨x,y⟩|⟨x,y⟩
    · exact ⟨(D.up_bound x y).trans (Nat.le_add_right _ _),
        (D.down_bound x y).trans (Nat.le_add_right _ _)⟩
    · exact ⟨(D.flip.down_bound x y).trans (Nat.le_add_left _ _),
        (D.flip.up_bound x y).trans (Nat.le_add_left _ _)⟩


end Diagram

end WilliamsSSE.Paper.Strip
end
