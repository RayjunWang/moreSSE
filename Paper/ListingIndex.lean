import Paper.ListingGroup

/-! # A finite upper certificate for the primitive marked count -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Listing
open Williams Williams.Components Primrec Checks
open Signed (Mat)
open Relation
variable {α β : Type} [Primcodable α] [Primcodable β]
  {N m n r k d i j : ℕ} {A : Mat m m}
  {v x y z w : List ℕ}

def separated (N : ℕ) (r : ℕ) (L : List (List ℕ)) : Prop :=
  ∀ i < r, ∀ j < r, readVec N (L.getD i []) = readVec N (L.getD j []) → i = j

def Sample (A : Mat m m) (N r : ℕ) (L : List (List ℕ)) : Prop :=
  separated N r L ∧ ∀ i < r, readVec N (L.getD i []) ∈ SG.group A N

theorem sample_le {L : List (List ℕ)} (s : Sample A N r L) :
    r ≤ Nat.card (SG.group A N) := by
  let a : Fin r → SG.group A N := fun i =>
    ⟨readVec N (L.getD i.val []),s.2 _ i.isLt⟩
  have t : Function.Injective a :=
    fun i j e => Fin.ext (s.1 _ i.isLt _ j.isLt (congrArg Subtype.val e))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective a t

theorem complete_sample (A : Mat m m) (N : ℕ) :
    ∃ L, Sample A N (Nat.card (SG.group A N)) L := by
  let e := (Finite.equivFin (SG.group A N)).symm
  let L := List.ofFn fun i => writeVec (e i).val
  have q (i : ℕ) (h : i < Nat.card (SG.group A N)) :
      readVec N (L.getD i []) = (e ⟨i,h⟩).val := by
    simp [L,List.getD_eq_getElem?_getD,h,read_write]
  refine ⟨L,fun i a j b t => ?_,fun i h => ?_⟩
  · rw [q _ a,q _ b] at t
    exact congrArg Fin.val (e.injective (Subtype.ext t))
  rw [q _ h]
  exact (e _).property

theorem index_iff (A : Mat m m) (N k : ℕ) :
    (SG.group A N).index ≤ k ↔
      ∃ w : ℕ × List (List ℕ), N.factorial ≤ k*w.1 ∧ Sample A N w.1 w.2 := by
  have b := (SG.group A N).index_mul_card
  rw [Layers.vectors_card] at b
  constructor
  · intro h
    obtain ⟨L,s⟩ := complete_sample A N
    exact ⟨(_,L),b.ge.trans (Nat.mul_le_mul_right _ h),s⟩
  rintro ⟨⟨r,L⟩,u,s⟩
  exact Nat.le_of_mul_le_mul_right
    (b.le.trans (u.trans (Nat.mul_le_mul_left k (sample_le s)))) Nat.card_pos

end WilliamsSSE.Paper.Listing
end
