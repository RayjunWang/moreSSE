import Paper.ListingUnique

/-! # A certificate for a duplicate-free list of unmarked classes -/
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

open Partners
variable {X₀ Y₀ : Square} {F G : ℕ → Code} {u₀ : List Code} {t : Code}

variable {T₀ : α → List Code} {L₀ : α → List Ticket} {F₀ G₀ : α → ℕ → Code}

abbrev Data := Code × ℕ × List Ticket

def Supports (A : Code) (T : List Code) (w : Data) :=
  Related (A,w.1) ∧ Recurrent (decode w.1).2 ∧ Roster (decode w.1).2 w.2.1 w.2.2 ∧
  Included w.2.1 T.length (endpoints w.2.2) (table T) ∧
  Included T.length w.2.1 (table T) (endpoints w.2.2)

def Cert (A : Code) (T : List Code) := Clean T ∧ ∃ w, Supports A T w

theorem cert_iff : Cert t u₀ ↔ Lists (decode t) u₀ := by
  constructor
  · rintro ⟨h,w,e,r,s,u,v⟩
    exact ⟨(move_source e (s.cover r)).move u v,h⟩
  rintro ⟨c,h⟩
  obtain ⟨b,e,r⟩ := recurrent_code (decode t)
  obtain ⟨n,L,s⟩ := roster r
  have a := move_source e (s.cover r)
  exact ⟨h,(b,n,L),e,r,s,a.sub c,c.sub a⟩

theorem endpoints_prim (hz : Primrec L₀) : Primrec₂ (fun x => endpoints (L₀ x)) :=
  (fst.comp ((list_getD default).comp (hz.comp fst) snd)).to₂

theorem table_prim (hz : Primrec T₀) : Primrec₂ (fun x => table (T₀ x)) :=
  ((list_getD default).comp (hz.comp fst) snd).to₂

theorem included_semi (ha : Primrec a) (hb : Primrec b)
    (hf : Primrec₂ F₀) (hg : Primrec₂ G₀) :
    Semi (fun x => Included (a x) (b x) (F₀ x) (G₀ x)) := by
  unfold Included
  apply Semi.all ha
  refine Semi.exists_of (R:=fun x : α × ℕ => fun j =>
    j < b x.1 ∧ Related (F₀ x.1 x.2,G₀ x.1 j)) ?_
  have e : Primrec (fun t : (α × ℕ) × ℕ => t.1.1) := fst.comp fst
  exact (Semi.of_prim (nat_lt.comp snd (hb.comp e))).and
    (semi_yes.comp (pair (hf.comp e (snd.comp fst)) (hg.comp e snd)))

theorem clean_semi (hz : Primrec T₀) : Semi (fun x => Clean (T₀ x)) := by
  have l := list_length.comp hz
  unfold Clean
  apply Semi.all l
  apply Semi.all (l.comp fst)
  have e : Primrec (fun t : (α × ℕ) × ℕ => t.1.1) := fst.comp fst
  have no := lift_negative (Linear.live_no Timing.primitive_realization Linear.certificates)
  exact (Semi.of_prim (Primrec.eq.comp (snd.comp fst) snd)).or
    (no.comp (pair ((table_prim hz).comp e (snd.comp fst)) ((table_prim hz).comp e snd)))

end WilliamsSSE.Paper.Listing
end
