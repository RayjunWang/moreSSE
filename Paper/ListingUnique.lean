import Paper.ListingCover

/-! # Removing duplicates gives an exact transversal -/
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

def Clean (v : List Code) :=
  ∀ i < v.length, ∀ j < v.length, i = j ∨
    ¬ SSE (decode (table v i)) (decode (table v j))

def Lists (A : Square) (v : List Code) :=
  Cover A v.length (table v) ∧ Clean v

theorem exact_list (A : Square) : ∃ v, Lists A v := by
  let e := (Finite.equivFin (Classes A)).symm
  choose f h using fun i => decode_surjective (e i).out.val
  let T := List.ofFn f
  have r : T.length = Nat.card (Classes A) := List.length_ofFn
  have w (i : ℕ) (t : i < Nat.card (Classes A)) :
      decode (table T i) = (e ⟨i,t⟩).out.val := by
    simp only [T,table,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem
      (by simpa using t : i < (List.ofFn f).length),Option.getD_some,List.getElem_ofFn]
    exact h _
  refine ⟨T,?_,?_⟩
  · rw [r]
    intro Y
    constructor
    · intro b
      let p : Partner A := ⟨Y,b⟩
      obtain ⟨i,q⟩ := e.surjective (point p)
      refine ⟨i,i.isLt,?_⟩
      rw [w _ i.isLt,q]
      exact point_eq.mp (point_out (point p)).symm
    rintro ⟨i,t,s⟩
    rw [w i t] at s
    exact join (e ⟨i,t⟩).out.property (sse_implies_shiftEquivalent _ _ (back s))
  unfold Clean
  rw [r]
  intro i hi j hj
  rw [w _ hi,w _ hj]
  exact or_iff_not_imp_left.mpr fun ne p => ne (congrArg Fin.val (e.injective (out_eq p)))

theorem Lists.inject (h : Lists X₀ u₀) {i j : ℕ} (p : i < u₀.length) (q : j < u₀.length)
    (r : SSE (decode (table u₀ i)) (decode (table u₀ j))) : i = j :=
  (h.2 _ p _ q).resolve_right (not_not.mpr r)

theorem Lists.length (s : Lists X₀ u₀) : u₀.length = Nat.card (Classes X₀) := by
  let x (i : Fin u₀.length) : Partner X₀ := ⟨_,s.1.self i i.isLt⟩
  have a : Function.Bijective (point ∘ x) := by
    constructor
    · exact fun i j e => Fin.ext (s.inject i.isLt j.isLt (point_eq.mp e))
    intro y
    obtain ⟨i,b,v⟩ := (s.1 _).mp y.out.property
    exact ⟨⟨i,b⟩,(point_eq.mpr (back v)).trans (point_out y)⟩
  simpa using Nat.card_congr (Equiv.ofBijective _ a)

theorem Lists.unique (h : Lists X₀ u₀) (Y : Square) :
    ShiftEquivalent X₀ Y ↔ ∃! i : Fin u₀.length, SSE Y (decode (table u₀ i)) := by
  rw [h.1]
  constructor
  · rintro ⟨i,p,t⟩
    exact ⟨⟨i,p⟩,t,fun j w => Fin.ext (h.inject j.isLt p ((back w).trans t))⟩
  rintro ⟨i,t,_⟩
  exact ⟨i,i.isLt,t⟩

end WilliamsSSE.Paper.Listing
end
