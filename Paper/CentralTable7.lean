import Paper.CentralUnit7

/-! # Residue characters on explicit units -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast

namespace Model7

theorem root0 : Relation g7 (2:ZMod 17) := by rw [relation];decide +kernel

def test0 : Test H := test false cyclic (by decide) (by decide) (e := 8) (by decide) root0

theorem entry0_0 : firstEntry (by decide) (2:ZMod 17) (cyclic.transport X0)=2 := by
  decide +kernel

theorem bit0_0 : (test0 unit0).toAdd=0 := by
  rw [test0,test_value,matrix0,entry0_0]
  decide +kernel

theorem entry0_1 : firstEntry (by decide) (2:ZMod 17) (cyclic.transport X1)=3 := by
  decide +kernel

theorem bit0_1 : (test0 unit1).toAdd=1 := by
  rw [test0,test_value,matrix1,entry0_1]
  decide +kernel

theorem entry0_2 : firstEntry (by decide) (2:ZMod 17) (cyclic.transport X2)=6 := by
  decide +kernel

theorem bit0_2 : (test0 unit2).toAdd=1 := by
  rw [test0,test_value,matrix2,entry0_2]
  decide +kernel

theorem entry0_3 : firstEntry (by decide) (2:ZMod 17) (cyclic.transport X3)=3 := by
  decide +kernel

theorem bit0_3 : (test0 unit3).toAdd=1 := by
  rw [test0,test_value,matrix3,entry0_3]
  decide +kernel

theorem entry0_4 : firstEntry (by decide) (2:ZMod 17) (cyclic.transport X4)=16 := by
  decide +kernel

theorem bit0_4 : (test0 unit4).toAdd=0 := by
  rw [test0,test_value,matrix4,entry0_4]
  decide +kernel

theorem root1 : Relation g7 (4:ZMod 17) := by rw [relation];decide +kernel

def test1 : Test H := test false cyclic (by decide) (by decide) (e := 8) (by decide) root1

theorem entry1_0 : firstEntry (by decide) (4:ZMod 17) (cyclic.transport X0)=4 := by
  decide +kernel

theorem bit1_0 : (test1 unit0).toAdd=0 := by
  rw [test1,test_value,matrix0,entry1_0]
  decide +kernel

theorem entry1_1 : firstEntry (by decide) (4:ZMod 17) (cyclic.transport X1)=9 := by
  decide +kernel

theorem bit1_1 : (test1 unit1).toAdd=0 := by
  rw [test1,test_value,matrix1,entry1_1]
  decide +kernel

theorem entry1_2 : firstEntry (by decide) (4:ZMod 17) (cyclic.transport X2)=5 := by
  decide +kernel

theorem bit1_2 : (test1 unit2).toAdd=1 := by
  rw [test1,test_value,matrix2,entry1_2]
  decide +kernel

theorem entry1_3 : firstEntry (by decide) (4:ZMod 17) (cyclic.transport X3)=2 := by
  decide +kernel

theorem bit1_3 : (test1 unit3).toAdd=0 := by
  rw [test1,test_value,matrix3,entry1_3]
  decide +kernel

theorem entry1_4 : firstEntry (by decide) (4:ZMod 17) (cyclic.transport X4)=16 := by
  decide +kernel

theorem bit1_4 : (test1 unit4).toAdd=0 := by
  rw [test1,test_value,matrix4,entry1_4]
  decide +kernel

theorem root2 : Relation g7 (3:ZMod 41) := by rw [relation];decide +kernel

def test2 : Test H := test false cyclic (by decide) (by decide) (e := 20) (by decide) root2

theorem entry2_0 : firstEntry (by decide) (3:ZMod 41) (cyclic.transport X0)=3 := by
  decide +kernel

theorem bit2_0 : (test2 unit0).toAdd=1 := by
  rw [test2,test_value,matrix0,entry2_0]
  decide +kernel

theorem entry2_1 : firstEntry (by decide) (3:ZMod 41) (cyclic.transport X1)=23 := by
  decide +kernel

theorem bit2_1 : (test2 unit1).toAdd=0 := by
  rw [test2,test_value,matrix1,entry2_1]
  decide +kernel

theorem entry2_2 : firstEntry (by decide) (3:ZMod 41) (cyclic.transport X2)=37 := by
  decide +kernel

theorem bit2_2 : (test2 unit2).toAdd=0 := by
  rw [test2,test_value,matrix2,entry2_2]
  decide +kernel

theorem entry2_3 : firstEntry (by decide) (3:ZMod 41) (cyclic.transport X3)=39 := by
  decide +kernel

theorem bit2_3 : (test2 unit3).toAdd=0 := by
  rw [test2,test_value,matrix3,entry2_3]
  decide +kernel

theorem entry2_4 : firstEntry (by decide) (3:ZMod 41) (cyclic.transport X4)=40 := by
  decide +kernel

theorem bit2_4 : (test2 unit4).toAdd=0 := by
  rw [test2,test_value,matrix4,entry2_4]
  decide +kernel

theorem root3 : Relation g7 (1:ZMod 11) := by rw [relation];decide +kernel

def test3 : Test H := test false cyclic (by decide) (by decide) (e := 5) (by decide) root3

theorem entry3_0 : firstEntry (by decide) (1:ZMod 11) (cyclic.transport X0)=1 := by
  decide +kernel

theorem bit3_0 : (test3 unit0).toAdd=0 := by
  rw [test3,test_value,matrix0,entry3_0]
  decide +kernel

theorem entry3_1 : firstEntry (by decide) (1:ZMod 11) (cyclic.transport X1)=1 := by
  decide +kernel

theorem bit3_1 : (test3 unit1).toAdd=0 := by
  rw [test3,test_value,matrix1,entry3_1]
  decide +kernel

theorem entry3_2 : firstEntry (by decide) (1:ZMod 11) (cyclic.transport X2)=8 := by
  decide +kernel

theorem bit3_2 : (test3 unit2).toAdd=1 := by
  rw [test3,test_value,matrix2,entry3_2]
  decide +kernel

theorem entry3_3 : firstEntry (by decide) (1:ZMod 11) (cyclic.transport X3)=3 := by
  decide +kernel

theorem bit3_3 : (test3 unit3).toAdd=0 := by
  rw [test3,test_value,matrix3,entry3_3]
  decide +kernel

theorem entry3_4 : firstEntry (by decide) (1:ZMod 11) (cyclic.transport X4)=10 := by
  decide +kernel

theorem bit3_4 : (test3 unit4).toAdd=1 := by
  rw [test3,test_value,matrix4,entry3_4]
  decide +kernel

theorem root4 : Relation g7 (10:ZMod 11) := by rw [relation];decide +kernel

def test4 : Test H := test false cyclic (by decide) (by decide) (e := 5) (by decide) root4

theorem entry4_0 : firstEntry (by decide) (10:ZMod 11) (cyclic.transport X0)=10 := by
  decide +kernel

theorem bit4_0 : (test4 unit0).toAdd=1 := by
  rw [test4,test_value,matrix0,entry4_0]
  decide +kernel

theorem entry4_1 : firstEntry (by decide) (10:ZMod 11) (cyclic.transport X1)=2 := by
  decide +kernel

theorem bit4_1 : (test4 unit1).toAdd=1 := by
  rw [test4,test_value,matrix1,entry4_1]
  decide +kernel

theorem entry4_2 : firstEntry (by decide) (10:ZMod 11) (cyclic.transport X2)=4 := by
  decide +kernel

theorem bit4_2 : (test4 unit2).toAdd=0 := by
  rw [test4,test_value,matrix2,entry4_2]
  decide +kernel

theorem entry4_3 : firstEntry (by decide) (10:ZMod 11) (cyclic.transport X3)=3 := by
  decide +kernel

theorem bit4_3 : (test4 unit3).toAdd=0 := by
  rw [test4,test_value,matrix3,entry4_3]
  decide +kernel

theorem entry4_4 : firstEntry (by decide) (10:ZMod 11) (cyclic.transport X4)=10 := by
  decide +kernel

theorem bit4_4 : (test4 unit4).toAdd=1 := by
  rw [test4,test_value,matrix4,entry4_4]
  decide +kernel


end Model7

end WilliamsSSE.Paper.Central
end

