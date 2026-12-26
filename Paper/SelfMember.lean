import Paper.SelfLine

/-! # Positive certificates for all listed group elements -/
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

def witnessed (A : Mat m m) (K : ℕ) (L : List Ticket) (f : List ℕ) :=
  ∃ (k : ℕ) (u v : List ℕ), Lag A A (rectangle m m u) (rectangle m m v) k ∧
    displays K L (rectangle m m u) (rectangle m m v) k f

def shownBy (c : Classifier A (Fin K)) (f : List ℕ) :=
  ∃ p ∈ c.actionGroup, f=line p

theorem witness_iff (s : Roster A K L) (r : Recurrent A) :
    witnessed A K L f ↔ shownBy (numbered s r) f := by
  constructor
  · rintro ⟨k,u,v,w,d⟩
    exact ⟨_,(numbered s r).permutation_mem w,(displays_iff s r w).mp d⟩
  rintro ⟨p,⟨U,V,k,w,h⟩,rfl⟩
  refine ⟨k,flatten U,flatten V,?_⟩
  rw [rectangle_flatten,rectangle_flatten]
  refine ⟨w,(displays_iff s r w).mpr (congrArg line ?_)⟩
  apply Equiv.ext
  intro i
  obtain ⟨x,rfl⟩ := (numbered s r).onto i
  rw [h,(numbered s r).permutation_apply]

def full (c : Classifier A (Fin K)) (F : List (List ℕ)) :=
  ∀ f, f ∈ F ↔ shownBy c f

theorem full_exists (c : Classifier A (Fin K)) : ∃ F, full c F := by
  classical
  let H := Finset.univ.filter fun p => p ∈ c.actionGroup
  refine ⟨H.toList.map line,fun f => ?_⟩
  simp only [H,List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,
    shownBy,eq_comm (a:=f)]

end WilliamsSSE.Paper.SelfAction
end
