import Paper.CentralUnit5

/-! # Residue characters on explicit units -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast

namespace Model5

theorem root0 : Relation g5 (10:ZMod 19) := by rw [relation];decide +kernel

def test0 : Test H := test true cyclic (by decide) (by decide) (e := 9) (by decide) root0

theorem entry0_0 : firstEntry (by decide) (10:ZMod 19) (cyclic.transport X0)=10 := by
  decide +kernel

theorem bit0_0 : (test0 unit0).toAdd=1 := by
  rw [test0,test_value,matrix0,entry0_0]
  decide +kernel

theorem entry0_1 : firstEntry (by decide) (10:ZMod 19) (cyclic.transport X1)=11 := by
  decide +kernel

theorem bit0_1 : (test0 unit1).toAdd=0 := by
  rw [test0,test_value,matrix1,entry0_1]
  decide +kernel

theorem root1 : Relation g5 (6:ZMod 23) := by rw [relation];decide +kernel

def test1 : Test H := test true cyclic (by decide) (by decide) (e := 11) (by decide) root1

theorem entry1_0 : firstEntry (by decide) (6:ZMod 23) (cyclic.transport X0)=6 := by
  decide +kernel

theorem bit1_0 : (test1 unit0).toAdd=0 := by
  rw [test1,test_value,matrix0,entry1_0]
  decide +kernel

theorem entry1_1 : firstEntry (by decide) (6:ZMod 23) (cyclic.transport X1)=11 := by
  decide +kernel

theorem bit1_1 : (test1 unit1).toAdd=1 := by
  rw [test1,test_value,matrix1,entry1_1]
  decide +kernel


end Model5

end WilliamsSSE.Paper.Central
end

