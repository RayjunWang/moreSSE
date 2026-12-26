import Paper.CentralSquare

/-! # The determinant of the residue table and the septic basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
open Criteria

namespace Model7

def array : ZMat 5 :=
  !![0,1,1,1,0;
     0,0,1,0,0;
     1,0,0,0,0;
     0,0,1,0,1;
     1,1,0,0,1]

theorem table_det : array.det = 1 := by
  simp only [det_succ_row_zero,det_isEmpty]
  decide +kernel

def fullTests : Fin 5 → Check H 2 := ![test0,test1,test2,test3,test4]
def fullSample : Fin 5 → H := ![unit0,unit1,unit2,unit3,unit4]

theorem minor_eq : minor fullTests fullSample = array.map (Int.castRingHom (ZMod 2)) := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact bit0_0
  · exact bit0_1
  · exact bit0_2
  · exact bit0_3
  · exact bit0_4
  · exact bit1_0
  · exact bit1_1
  · exact bit1_2
  · exact bit1_3
  · exact bit1_4
  · exact bit2_0
  · exact bit2_1
  · exact bit2_2
  · exact bit2_3
  · exact bit2_4
  · exact bit3_0
  · exact bit3_1
  · exact bit3_2
  · exact bit3_3
  · exact bit3_4
  · exact bit4_0
  · exact bit4_1
  · exact bit4_2
  · exact bit4_3
  · exact bit4_4

theorem square_basis :
    Function.Bijective (linear (p:=2) (bundle fullTests)) ∧ Complete 2 fullSample := by
  have h : PrimitiveGraph A := ⟨inferInstance,9,by decide,fun i j => (A_positive i j).ne'⟩
  obtain ⟨t,r⟩ := Criteria.rank_bound 2 h unimodular
  rw [limits.2] at r
  have d : (minor fullTests fullSample).det ≠ 0 := by
    rw [minor_eq]
    change ((Int.castRingHom (ZMod 2)).mapMatrix array).det ≠ 0
    rw [← RingHom.map_det,table_det,map_one]
    exact one_ne_zero
  exact ⟨basis_of_minor r d,complete_of_minor r d⟩

end Model7

end WilliamsSSE.Paper.Central
end
