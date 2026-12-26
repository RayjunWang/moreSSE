import Paper.ListingTotal

/-! # A finite record for a recurrent marked partner -/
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

abbrev Ticket := Code × ℕ × List ℕ × List ℕ

def first (m : ℕ) (t : Ticket) := rectangle m t.1.1 t.2.2.1
def last (m : ℕ) (t : Ticket) := rectangle t.1.1 m t.2.2.2

def good (A : Mat m m) (t : Ticket) :=
  Recurrent (decode t.1).2 ∧ Lag A (decode t.1).2 (first m t) (last m t) t.2.1

def different (m : ℕ) (p q : Ticket) :=
  Recurrent (decode p.1).2 ∧ Recurrent (decode q.1).2 ∧
    Lag (decode p.1).2 (decode q.1).2 (last m p * first m q) (last m q * first m p)
      (q.2.1 + p.2.1) ∧
    ¬Realizes (decode p.1).2 (decode q.1).2 (last m p * first m q)

def asMark {t : Ticket} (e : good A t) : Mark A := tagged e.1 e.2

theorem different_iff {p q : Ticket} (a : good A p) (b : good A q) :
    different m p q ↔ ¬Same (asMark a) (asMark b) :=
  ⟨fun h => h.2.2.2,fun t => ⟨a.1,b.1,compose a.2.flip b.2,t⟩⟩

theorem pack_numbered {C : Mat n n} {U : Mat m n} {V : Mat n m}
    (c : Recurrent C) (s : Lag A C U V k) :
    ∃ t : Ticket, ∃ h : good A t, Same (tagged c s) (asMark h) := by
  let t : Ticket := ((n,flatten C),k,flatten U,flatten V)
  have x : first m t = U := rectangle_flatten _
  have y : last m t = V := rectangle_flatten _
  have z : (decode t.1).2 = C := rectangle_flatten _
  have h : good A t := by
    change Recurrent (decode t.1).2 ∧ Lag A (decode t.1).2 (first m t) (last m t) k
    rw [x,y,z]
    exact ⟨c,s⟩
  refine ⟨t,h,?_⟩
  change Realizes C (decode t.1).2 (V*first m t)
  rw [x,z,s.last]
  exact Actions.word (Action.Word.delay _ _)

theorem pack (x : Mark A) :
    ∃ t : Ticket, ∃ h : good A t, Same x (asMark h) := by
  let e := (Fintype.equivFin x.target).symm
  let y := Joint.rename x (Equiv.refl _) e
  have w : Same x y := by
    have t := (Joint.compare_names (V:=x.V) (H':=x.U)
      (Equiv.refl _) e (Equiv.refl _)).mpr (Same.self x)
    exact t
  obtain ⟨t,h,q⟩ := pack_numbered (rec_change x.live e) (lag_change x.lag (Equiv.refl _) e)
  exact ⟨t,h,w.trans q⟩

end WilliamsSSE.Paper.Listing
end
