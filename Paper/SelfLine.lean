import Paper.SelfFailure

/-! # Each successful row is exactly the permutation it claims -/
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

theorem displays_iff (s : Roster A K L) (r : Recurrent A) (w : Lag A A U V k) :
    displays K L U V k f ↔ f = line ((numbered s r).permutation w) := by
  let p := (numbered s r).permutation w
  have d (i j : Fin K) := rejects_iff s r w i j
  constructor
  · rintro ⟨a,b⟩
    apply List.ext_getElem
    · rw [a,line,List.length_ofFn]
    intro i h g
    let e : Fin K := ⟨i,h.trans_eq a⟩
    have z := (b _ e.isLt _ (p e).isLt).resolve_right fun u => (d e (p e)).mp u rfl
    have y := z.trans (read_line p e).symm
    change f.getD i 0=(line p).getD i 0 at y
    change _ < (line p).length at g
    rwa [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h,List.getElem?_eq_getElem g] at y
  rintro rfl
  refine ⟨List.length_ofFn,fun i h j g => ?_⟩
  by_cases z : p ⟨i,h⟩=⟨j,g⟩
  · exact .inl ((read_line p ⟨i,h⟩).trans (congrArg Fin.val z))
  exact .inr ((d ⟨i,h⟩ ⟨j,g⟩).mpr z)

end WilliamsSSE.Paper.SelfAction
end
