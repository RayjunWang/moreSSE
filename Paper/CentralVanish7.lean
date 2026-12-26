import Paper.CentralTable7
import Paper.CentralReal7

/-! # Vanishing on the unimodular centralizer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast

namespace Model7

def v : Fin 4 → Test H := ![test2,test1*test2*test3*test4,test1,test0*test2*test3*test4]

def sample : Fin 4 → H := ![unit0,unit1,unit2,unit3]

theorem independent (i j : Fin 4) : (v i (sample j)).toAdd=if j=i then (1:Bit) else 0 := by
  fin_cases i <;> fin_cases j
  · change (test2 unit0).toAdd=_
    rw [bit2_0]
    decide
  · change (test2 unit1).toAdd=_
    rw [bit2_1]
    decide
  · change (test2 unit2).toAdd=_
    rw [bit2_2]
    decide
  · change (test2 unit3).toAdd=_
    rw [bit2_3]
    decide
  · change (test1 unit0).toAdd + (test2 unit0).toAdd + (test3 unit0).toAdd + (test4 unit0).toAdd=_
    rw [bit1_0,bit2_0,bit3_0,bit4_0]
    decide
  · change (test1 unit1).toAdd + (test2 unit1).toAdd + (test3 unit1).toAdd + (test4 unit1).toAdd=_
    rw [bit1_1,bit2_1,bit3_1,bit4_1]
    decide
  · change (test1 unit2).toAdd + (test2 unit2).toAdd + (test3 unit2).toAdd + (test4 unit2).toAdd=_
    rw [bit1_2,bit2_2,bit3_2,bit4_2]
    decide
  · change (test1 unit3).toAdd + (test2 unit3).toAdd + (test3 unit3).toAdd + (test4 unit3).toAdd=_
    rw [bit1_3,bit2_3,bit3_3,bit4_3]
    decide
  · change (test1 unit0).toAdd=_
    rw [bit1_0]
    decide
  · change (test1 unit1).toAdd=_
    rw [bit1_1]
    decide
  · change (test1 unit2).toAdd=_
    rw [bit1_2]
    decide
  · change (test1 unit3).toAdd=_
    rw [bit1_3]
    decide
  · change (test0 unit0).toAdd + (test2 unit0).toAdd + (test3 unit0).toAdd + (test4 unit0).toAdd=_
    rw [bit0_0,bit2_0,bit3_0,bit4_0]
    decide
  · change (test0 unit1).toAdd + (test2 unit1).toAdd + (test3 unit1).toAdd + (test4 unit1).toAdd=_
    rw [bit0_1,bit2_1,bit3_1,bit4_1]
    decide
  · change (test0 unit2).toAdd + (test2 unit2).toAdd + (test3 unit2).toAdd + (test4 unit2).toAdd=_
    rw [bit0_2,bit2_2,bit3_2,bit4_2]
    decide
  · change (test0 unit3).toAdd + (test2 unit3).toAdd + (test3 unit3).toAdd + (test4 unit3).toAdd=_
    rw [bit0_3,bit2_3,bit3_3,bit4_3]
    decide

theorem flat (i : Fin 4) : parity A false (sample i)=1 := by
  fin_cases i
  · exact vanishes0
  · exact vanishes1
  · exact vanishes2
  · exact vanishes3

theorem minus (x : H) (e : matrix x= -1) : parity A false x=1 ∧ ∀ i, v i x=1 := by
  have t : x=unit4 := matrix_inj (e.trans (show (-1:ZMat 7)=matrix unit4 by decide +kernel))
  subst x
  refine ⟨vanishes4,fun i => Multiplicative.toAdd.injective ?_⟩
  fin_cases i
  · change (test2 unit4).toAdd=0
    exact bit2_4
  · change (test1 unit4).toAdd + (test2 unit4).toAdd + (test3 unit4).toAdd + (test4 unit4).toAdd=0
    rw [bit1_4,bit2_4,bit3_4,bit4_4]
    decide
  · change (test1 unit4).toAdd=0
    exact bit1_4
  · change (test0 unit4).toAdd + (test2 unit4).toAdd + (test3 unit4).toAdd + (test4 unit4).toAdd=0
    rw [bit0_4,bit2_4,bit3_4,bit4_4]
    decide

theorem vanishing (x : H) : charge x=0 :=
  self_test cyclic (by decide) rank_bound v sample minus flat independent x

end Model7

end WilliamsSSE.Paper.Central
end

