import Paper.PlaceShort

/-! # The five-state relative class cancels exactly when order is forgotten -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
open Criteria

namespace Model5
open Second
open scoped Fin.CommRing Fin.NatCast

theorem sign_needed :
    (SG.rule 2).cost forward backward ≠ 0 ∧
    charge (Criteria.negative A) + (SG.rule 2).cost forward backward = 0 ∧
    ¬ Later A (matrix (Criteria.negative A)) ∧
    ∀ x : group A true, charge x + (SG.rule 2).cost forward backward ≠ 0 := by
  have y := sparse.detect crossA crossB
  rw [value] at y
  have z : (SG.rule 2).cost forward backward ≠ 0 := by
    intro e
    rw [e,map_zero] at y
    exact (by decide : (0:Bit) ≠ ((-3:ℤ):Bit)) y
  refine ⟨z,?_,minus_forbidden unimodular,fun x => ?_⟩
  · have b := sparse.detect (forward_eq (Criteria.negative A)) (reverse_eq (Criteria.negative A))
    have i : (Criteria.negative A)⁻¹ = Criteria.negative A := inv_eq_of_mul_eq_one_right
      (by rw [← pow_two,neg_square])
    have r : reverse (Criteria.negative A) = -ints A := by
      rw [reverse,i,show matrix (Criteria.negative A) = -1 by rfl,neg_mul,one_mul]
    rw [r,show matrix (Criteria.negative A) = -1 by rfl,minus_value] at b
    apply read_injective
    rw [map_add,map_zero,y]
    have e : read (charge (Criteria.negative A)) = ((-1:ℤ):Bit) := by
      rw [charge,r,show matrix (Criteria.negative A) = -1 by rfl]
      exact b
    rw [e]
    decide
  · rw [vanishing,zero_add]
    exact z
end Model5

end WilliamsSSE.Paper.Central
end
