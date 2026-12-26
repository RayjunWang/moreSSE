import Paper.ComparisonReturn

/-! # Passing back to the one-step matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {I : Type} [Fintype I] [LinearOrder I] {A : Matrix I I ℕ}
  {q k m n p l : ℕ} {g : I → ℕ} {X Y Z U V W : Matrix I I ℤ}
  {B C : Matrix I I ℕ}

theorem Switch.recurrent (a : Switch A q Z) (h : Lag A A B C (q*k))
    (e : ints B=ints A^(q*l)*Z) (u : Under A q (ints B)) (v : Under A q (ints C))
    (ra : Components.Recurrent A) (f : ∀ i, (A^q) i i≠0) : Realizes A A B := by
  let g := Components.levels A
  have y : Filtered g g A := levels_filtered _
  have z : Internal g A := levels_internal _
  have t := u.names y
  have r := v.names y
  refine ordered_extension h ra ra y y t r z z ?_
  intro i
  by_cases m : ∃ j, g j=i
  · obtain ⟨j,b⟩ := m
    apply (a.cell y i).irred (h.restrict y y t r i)
      (Prescription.diagonal y (a.allowed y) e i) (u.cell y i) (v.cell y i)
      (recurrent_block y ra i) (internal_block y z i) _ ⟨j,b⟩
    intro k
    erw [power_block y q i]
    exact f k.val
  · have none : ∀ k : Cell g i, False := fun k => m ⟨k,k.property⟩
    exact empty_realizes none none

end WilliamsSSE.Paper.Comparison
end
