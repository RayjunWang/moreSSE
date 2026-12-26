import Paper.SelfRepresentative
import Paper.ListingAlgorithm

/-! # Numbering all marked classes by a certified list -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SelfAction
open Williams Williams.PositiveDelay Williams.Components Matrix _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Linear (Lifts natural_iff postpone concat)
variable {m n p k l j q i N b d K : ℕ} {A : Mat m m} {B : Mat n n}
  {U V W Y : Mat m m} {X Z : Matrix (Fin m) (Fin m) ℤ} {E : Type}
open Listing (Ticket row asMark Roster)
open Checks
variable {L : List Ticket} {t t' : Ticket} {f : List ℕ} {F : List (List ℕ)}

variable (s : Roster A K L) (r : Recurrent A)

def index (x : Mark A) : Fin K := (s.covers r x).choose

theorem at_index (x : Mark A) : Same x (row s (index s r x)) := (s.covers r x).choose_spec

theorem unique_index (i : Fin K) : index s r (row s i) = i :=
  s.independent _ _ (at_index s r (row s i)).symm

def numbered : Classifier A (Fin K) where
  pay := index s r
  test x y := by
    constructor
    · intro t
      exact s.independent _ _ (((at_index s r x).symm.trans t).trans (at_index s r y))
    intro e
    have h := at_index s r x
    rw [e] at h
    exact h.trans (at_index s r y).symm
  onto j := ⟨row s j,unique_index s r j⟩

theorem numbered_row (i : Fin K) : (numbered s r).pay (row s i) = i :=
  unique_index s r i

def line (p : Equiv.Perm (Fin K)) : List ℕ := List.ofFn fun i => (p i).val

theorem read_line (p : Equiv.Perm (Fin K)) (i : Fin K) :
    (line p).getD i.val 0 = (p i).val := by
  have j : i.val < (line p).length := by rw [line,List.length_ofFn];exact i.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem j,Option.getD_some]
  exact List.getElem_ofFn j

theorem line_inj : Function.Injective (line (K:=K)) := by
  intro p f e
  exact Equiv.ext fun i => Fin.ext (by rw [← read_line,← read_line,e])

end WilliamsSSE.Paper.SelfAction
end
