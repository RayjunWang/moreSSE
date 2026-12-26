import Paper.CentralTable5
import Paper.CentralReal5

/-! # Vanishing on the ordered unimodular centralizer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast

namespace Model5

def v : Fin 2 → Test H := ![test0,test1]

def sample : Fin 2 → H := ![unit0,unit1]

theorem independent (i j : Fin 2) : (v i (sample j)).toAdd=if j=i then (1:Bit) else 0 := by
  fin_cases i <;> fin_cases j
  · change (test0 unit0).toAdd=_
    rw [bit0_0]
    decide
  · change (test0 unit1).toAdd=_
    rw [bit0_1]
    decide
  · change (test1 unit0).toAdd=_
    rw [bit1_0]
    decide
  · change (test1 unit1).toAdd=_
    rw [bit1_1]
    decide

theorem flat (i : Fin 2) : parity A true (sample i)=1 := by
  fin_cases i
  · exact vanishes0
  · exact vanishes1

theorem minus (x : H) (e : matrix x= -1) : parity A true x=1 ∧ ∀ i, v i x=1 := by
  exact (ordered_sign unimodular x e).elim

theorem vanishing (x : H) : charge x=0 :=
  self_test cyclic (by decide) rank_bound v sample minus flat independent x

end Model5

end WilliamsSSE.Paper.Central
end

