import Paper.PrescribePhase

/-! # A small signed query at one vertex per communicating class -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}

def classes (test : Test) (A : Matrix I I ℕ) (B : Matrix J J ℕ) (X : Matrix I J ℤ) : Bool :=
  let g := levelNo A
  let h := transfer A g X
  allTrue fun x =>
    if representative A x = x then
      one test (block g (g x) (g x) A) (block h (g x) (g x) B)
        (part g h (g x) (early A X)) ⟨x,rfl⟩
    else true

theorem classes_iff {test : Test} (ok : Correct test) (w : Admissible A B X)
    (ra : Components.Recurrent A) (rb : Components.Recurrent B) :
    classes test A B X = true ↔ Lifts A B X := by
  let g := levelNo A
  have a : Filtered g g A := levelNo_filtered A
  have ia : Internal g A := levelNo_internal A
  have w' : Admissible A B (early A X) := w.later _
  obtain ⟨k,U,V,l,r,e⟩ := w'.witness
  let h := advance g U
  have u : Filtered g h U := advancing g U
  obtain ⟨b,v⟩ := r.order a
  have eq (i : ℕ) (o : Cell g i) := (one_iff ok (w.diagonal a r e i).1 (recurrent_block a ra i)
    (recurrent_block b rb i) (internal_block a ia i) o).trans (w.diagonal a r e i).2
  have f : Lifts A B X ↔ Realizes A B U :=
    (postpone (Fintype.card I)).symm.trans (lift_iff e)
  unfold classes
  dsimp only
  rw [transfer_eq (levelNo_filtered A) e,allTrue_iff,f]
  constructor
  · intro t
    apply ordered_extension r ra rb a b u v ia (r.move_internal a u v ia rb)
    intro i
    by_cases mem : ∃ x, g x = i
    · obtain ⟨x,d⟩ := mem
      have c : g (representative A x) = i := (same_level (rep_pred A x)).trans d
      have q := t (representative A x)
      simp only [same_rep (rep_pred A x), ↓reduceIte] at q
      rw [← c]
      exact (eq _ ⟨representative A x,rfl⟩).mp q
    · have z : ¬∃ y, h y = i := fun e => mem ((r.correspondence a u v ra rb b i).mpr e)
      exact empty_realizes (fun x => mem ⟨x,x.property⟩) (fun y => z ⟨y,y.property⟩)
  · intro q x
    split
    · exact (eq _ ⟨x,rfl⟩).mpr (Realizes.project a ra q (g x))
    · rfl

end WilliamsSSE.Paper.Prescription
