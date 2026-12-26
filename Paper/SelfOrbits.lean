import Paper.SelfReport
import Mathlib.Data.Setoid.Basic

/-! # Reading orbits from the output and classifying all shift-equivalent inputs -/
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

open Partners

def Orbit (F : List (List ℕ)) (i j : Fin K) :=
  ∃ f ∈ F, f.getD j.val 0=i.val

theorem orbit_iff (s : Roster A K L) (r : Recurrent A) (h : full (numbered s r) F)
    (i j : Fin K) :
    SSE (decode (Listing.endpoints L i)) (decode (Listing.endpoints L j)) ↔ Orbit F i j := by
  rw [finite_chain]
  change Subdivision.SSE (row s i).B (row s j).B ↔ _
  rw [(numbered s r).orbits,numbered_row,numbered_row]
  constructor
  · rintro ⟨p,g,e⟩
    exact ⟨line p,(h _).mpr ⟨p,g,rfl⟩,by rw [read_line,e]⟩
  rintro ⟨f,g,q⟩
  obtain ⟨p,v,rfl⟩ := (h f).mp g
  exact ⟨p,v,Fin.ext ((read_line p j).symm.trans q)⟩

def endpoint {a : Square} (h : Listing.Cover a K (Listing.endpoints L))
    (i : Fin K) : Partner a :=
  ⟨_,(h _).mpr ⟨i.val,i.isLt,.refl⟩⟩

theorem onto_classes {a : Square} (h : Listing.Cover a K (Listing.endpoints L)) :
    Function.Surjective (fun i => point (endpoint h i)) := by
  intro x
  obtain ⟨i,b,g⟩ := (h _).mp x.out.property
  exact ⟨⟨i,b⟩,(point_eq.mpr (back g)).trans (point_out x)⟩

theorem orbit_count {a : Code} {w : Report} (h : Correct a w) :
    ∃ S : Setoid (Fin w.2.1), (∀ i j, S.r i j ↔ Orbit w.2.2.2 i j) ∧
      Nat.card (Quotient S) = Nat.card (Classes (decode a)) := by
  obtain ⟨e,r,s,t⟩ := h
  have z := Listing.move_source e (s.cover r)
  let u := fun i => point (endpoint z i)
  refine ⟨Setoid.ker u,fun i j => ?_,Nat.card_congr
    (Setoid.quotientKerEquivOfSurjective u (onto_classes z))⟩
  exact point_eq.trans (orbit_iff s r t i j)

end WilliamsSSE.Paper.SelfAction
end
