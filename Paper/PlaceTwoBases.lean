import Paper.PlaceFreeRank
import Paper.CentralSquareSeven

/-! # The actual bases and ranks for the two examples -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
open Criteria

namespace Model5

theorem residue_basis :
    ∃ b : Module.Basis (Fin 2) (ZMod 2) (Powers H 2),
      ∀ i, b i = (project H 2 (sample i)).toAdd := by
  obtain ⟨t,w⟩ := ordered_bound 2 unimodular
  rw [limits.1] at w
  exact unit_basis (t:=v) w (by rw [minor_eq,det_one]; exact one_ne_zero)

theorem ordered_rank : Module.finrank ℤ (Additive H) = 2 := by
  obtain ⟨b,_⟩ := residue_basis
  rw [← rank_ordered 2 unimodular,Module.finrank_eq_card_basis b,Fintype.card_fin]

end Model5
namespace Model7

theorem residue_basis :
    ∃ b : Module.Basis (Fin 5) (ZMod 2) (Powers H 2),
      ∀ i, b i = (project H 2 (fullSample i)).toAdd := by
  obtain ⟨t,w⟩ := Criteria.rank_bound 2 result.primitive_left unimodular
  rw [limits.2] at w
  apply unit_basis (t:=fullTests) w
  rw [minor_eq]
  change ((Int.castRingHom (ZMod 2)).mapMatrix array).det ≠ 0
  rw [← RingHom.map_det,table_det,map_one]
  exact one_ne_zero

theorem ordered_rank : Module.finrank ℤ (Additive (group A true)) = 4 := by
  obtain ⟨b,_⟩ := residue_basis
  have e := rank_signed 2 result.primitive_left unimodular
  rw [Module.finrank_eq_card_basis b,Fintype.card_fin,if_pos rfl] at e
  omega

end Model7

end WilliamsSSE.Paper.Central
end
