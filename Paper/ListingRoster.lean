import Paper.ListingTicket

/-! # A product upper bound and an independent family of that size certify coverage -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Listing
open Williams Williams.Components Primrec Checks
open Signed (Mat)
open Relation
variable {α β : Type} [Primcodable α] [Primcodable β]
  {N m n r k d i j : ℕ} {A : Mat m m}
  {v x y z w : List ℕ}

variable {a b c f l j₀ : α → ℕ} {P : Family a a}
  {X Y : (x : α) → SG.Vector (b x)}
  {u v₀ w₀ : α → List ℕ} {T : α → List (List ℕ)}

open Corners
open WilliamsSSE.Paper.Joint (Count)
variable {I : Type} [Fintype I] [DecidableEq I] {B : Matrix I I ℕ}

open WilliamsSSE.Paper.Joint (Mark tagged Same)
open Actions (compose)

variable {L : List Ticket} {p q : Ticket}

def Roster (A : Mat m m) (k : ℕ) (L : List Ticket) :=
  Total A k ∧ (∀ i < k, good A (L.getD i default)) ∧
    ∀ i < k, ∀ j < k, i = j ∨ different m (L.getD i default) (L.getD j default)

def row (s : Roster A k L) (i : Fin k) : Mark A := asMark (s.2.1 _ i.isLt)

theorem Roster.independent (s : Roster A k L) : Joint.Independent (row s) := by
  intro i j e
  exact Fin.ext ((s.2.2 _ i.isLt _ j.isLt).resolve_right fun v =>
    (different_iff (s.2.1 _ i.isLt) (s.2.1 _ j.isLt)).mp v e)

theorem Roster.covers (s : Roster A k L) (r : Recurrent A) (x : Mark A) :
    ∃ i, Same x (row s i) := by
  obtain ⟨n,⟨c⟩,nk⟩ := s.1.sound r
  let f := c.pay ∘ row s
  have t : Function.Injective f :=
    fun {i j} e => s.independent i j ((c.test _ _).mpr e)
  have b : Fintype.card (Fin k) = Fintype.card (Fin n) :=
    le_antisymm (Fintype.card_le_of_injective f t) (by simpa using nk)
  obtain ⟨i,h⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨t,b⟩).2 (c.pay x)
  exact ⟨i,(c.test _ _).mpr h.symm⟩

theorem full_list (k : ℕ) (s : Total A k) (f : Fin k → Ticket)
    (h : ∀ i, good A (f i)) (u : Joint.Independent (fun i => asMark (h i))) :
    Roster A k (List.ofFn f) := by
  have g (i : ℕ) (p : i < k) : (List.ofFn f).getD i default = f ⟨i,p⟩ := by
    simp [List.getD_eq_getElem?_getD,p]
  refine ⟨s,fun i t => ?_,fun i t j b => ?_⟩
  · rw [g i t];exact h _
  rw [g i t,g j b]
  exact or_iff_not_imp_left.mpr fun e => (different_iff (h _) (h _)).mpr fun w =>
    e (congrArg Fin.val (u _ _ w))

theorem roster (r : Recurrent A) : ∃ k L, Roster A k L := by
  obtain ⟨k,s,⟨c⟩⟩ := total_exact r
  choose f e using c.onto
  choose p t h using fun i => pack (f i)
  refine ⟨k,List.ofFn p,full_list k s p t ?_⟩
  intro i j w
  have a := ((c.test _ _).mp ((h i).trans (w.trans (h j).symm)))
  exact (e i).symm.trans (a.trans (e j))

end WilliamsSSE.Paper.Listing
end
