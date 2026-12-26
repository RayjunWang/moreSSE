import Paper.HistoryLength

/-!
# Fixed registers holding the entire random tape and slot history
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

/-- The extra slot also covers a zero bound. Only the other slots can be
occupied at the end of an interaction with exactly j slots. -/
abbrev Buffer (p : Params) (A B : Type) (j : ℕ) :=
  B × (Fin (j+1) → Option (Row p A))

def image (j : ℕ) (r : B) (l : List (Row p A)) : Buffer p A B j :=
  (r,fun i => l[i.val]?)

def push {j : ℕ} (l : Buffer p A B j) (e : Row p A) : Buffer p A B j :=
  (l.1, fun i => if i.val = 0 then some e else l.2 ⟨i.val-1,by omega⟩)

theorem push_image (j : ℕ) (r : B) (l : List (Row p A)) (e : Row p A) :
    image j r (e :: l) = push (image j r l) e := by
  refine Prod.ext rfl ?_
  funext i
  rcases i with ⟨_ | i,h⟩ <;> simp [image,push]

theorem complete {j : ℕ} (r : B) {l : List (Row p A)} (h : l.length = j)
    (i : Fin j) :
    (image j r l).2 i.castSucc = some (l[i.val]'(by omega)) := by
  exact List.getElem?_eq_getElem (by simp [h])

theorem last_empty {j : ℕ} (r : B) {l : List (Row p A)} (h : l.length = j) :
    (image j r l).2 (Fin.last j) = none :=
  List.getElem?_eq_none (by simp [h])

theorem image_inj {j : ℕ} {r t : B} {l w : List (Row p A)}
    (h : l.length = j) (g : w.length = j) :
    image j r l = image j t w ↔ r = t ∧ l = w := by
  refine ⟨fun e => ⟨congrArg Prod.fst e,?_⟩,by rintro ⟨rfl,rfl⟩;rfl⟩
  apply List.ext_getElem (h.trans g.symm)
  intro i hi hj
  let z : Fin j := ⟨i,by omega⟩
  have d := congrArg (fun b => b.2 z.castSucc) e
  rw [complete _ h,complete _ g] at d
  exact Option.some.inj d

def recorded (V : Plan p A) (B : Type) (j : ℕ) : Plan p (A × Buffer p A B j) :=
  watch V push

theorem records (V : Plan p A) (j : ℕ) (r : B) :
    Compatible (collect V) (recorded V B j) (move (image j r)) :=
  change V _ _ _ (push_image j r)

end SSEID.Circuit.History
end
