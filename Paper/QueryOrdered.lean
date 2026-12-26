import Paper.QueryPrimitive

/-! # Precisely the local problems needed at the communicating classes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open Prescription (Admissible early transfer)
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℤ}

theorem component_queries (w : Admissible A B U) (ra : Components.Recurrent A)
    (rb : Components.Recurrent B) :
    let g := levelNo A
    let h := transfer A g U
    let C := fun i => block g i i A
    let D := fun i => block h i i B
    let Y := fun i => part g h i (early A U)
    (∀ i, Components.Recurrent (C i) ∧ Components.Recurrent (D i) ∧
      Communicates (C i) ∧ Admissible (C i) (D i) (Y i)) ∧
      ((∀ x, Lifts (C (g x)) (D (g x)) (Y (g x))) ↔ Lifts A B U) := by
  intro g
  have a : Filtered g g A := levelNo_filtered A
  have ia : Internal g A := levelNo_internal A
  have w' : Admissible A B (early A U) := w.later _
  obtain ⟨k,P,Q,l,r,e⟩ := w'.witness
  let h := advance g P
  have u : Filtered g h P := advancing g P
  obtain ⟨b,v⟩ := r.order a
  have f : Lifts A B U ↔ Realizes A B P :=
    (postpone (Fintype.card I)).symm.trans (Prescription.lift_iff e)
  rw [Prescription.transfer_eq a e,f]
  refine ⟨fun i => ⟨recurrent_block a ra i,recurrent_block b rb i,
    internal_block a ia i,(w.diagonal a r e i).1⟩,?_,?_⟩
  · intro t
    apply ordered_extension r ra rb a b u v ia (r.move_internal a u v ia rb)
    intro i
    by_cases mem : ∃ x, g x = i
    · obtain ⟨x,rfl⟩ := mem
      exact (w.diagonal a r e _).2.mp (t x)
    have z : ¬∃ y, h y = i := fun e => mem ((r.correspondence a u v ra rb b i).mpr e)
    exact empty_realizes (fun x => mem ⟨x,x.property⟩) (fun y => z ⟨y,y.property⟩)
  · exact fun q x => (w.diagonal a r e _).2.mpr (Realizes.project a ra q (g x))

end WilliamsSSE.Paper.Machine
end
