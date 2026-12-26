import Paper.CutLevel

/-! # The local lift criterion on an irreducible component -/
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

theorem primitive_query (w : Admissible A B U) (ra : Components.Recurrent A)
    (rb : Components.Recurrent B) (ia : Communicates A) (o : I) :
    let p := PositiveDelay.period A o
    let g := label A o p
    let h := transfer (A^p) g U
    let C := block g 0 0 (A^p)
    let D := block h 0 0 (B^p)
    let Y := part g h 0 (early (A^p) U)
    PrimitiveGraph C ∧ PrimitiveGraph D ∧ Admissible C D Y ∧ (Lifts C D Y ↔ Lifts A B U) := by
  intro p g
  obtain ⟨c,_,_⟩ := computed_phases ra ia o
  have hp : 0 < p := c.positive
  obtain ⟨k,P,Q,l,r,e⟩ := w.multiple hp
  have f := computed_choice r ra rb ia o
  have a : Filtered g g (A^p) := c.returns.filtered
  have z := (w.power hp).diagonal a (r.raise hp) e 0
  rw [Prescription.transfer_eq a e,Prescription.late_iff e]
  exact ⟨f.source,f.target,z.1,z.2.trans (phase_reduction r ra rb f.first f.last f.aligned).symm⟩

end WilliamsSSE.Paper.Machine
end
