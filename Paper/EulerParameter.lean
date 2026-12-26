import Paper.SymbolProduct

/-! # The abelian group with addition x+z−yxz on series without constant term -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Euler
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Symbols (plus plus_mul)
open Residues Finset
variable {m n i j l : ℕ}

abbrev A (m : ℕ) := RingAt (m+1)
abbrev T (m : ℕ) := tau (m+1)
abbrev ev (m : ℕ) := aug (Nat.succ_pos m)

@[ext]
structure Part (y : A m) where
  val : A m
  clean : ev m val=0
variable {x y z : A m}

theorem Part.ok (a : Part y) : Permitted (Nat.succ_pos m) a.val y := by
  rw [Permitted,map_mul,a.clean,zero_mul]

namespace Part
def join (a b : Part y) : Part y :=
  ⟨plus y a.val b.val, by rw [plus,map_add,a.clean,map_mul,b.clean,zero_mul,zero_add]⟩

def opp (a : Part y) : Part y :=
  ⟨-a.val*Residues.inv a.val y,by rw [map_mul,map_neg,a.clean,neg_zero,zero_mul]⟩

theorem join_comm (a b : Part y) : join a b = join b a := by
  apply Part.ext
  simp only [join,plus]
  ring

theorem join_opp (a : Part y) : join (opp a) a = ⟨0,map_zero _⟩ := by
  rw [join_comm]
  apply Part.ext
  change a.val+ -a.val*Residues.inv a.val y*(1-y*a.val)=0
  rw [mul_comm y,mul_assoc,mul_comm (Residues.inv _ _),a.ok.unit,mul_one,add_neg_cancel]

instance : Zero (Part y) := ⟨⟨0,map_zero _⟩⟩
instance : Add (Part y) := ⟨join⟩
instance : Neg (Part y) := ⟨opp⟩
instance : AddCommGroup (Part y) where
  add_comm := join_comm
  add_assoc a b c := by
    change join (join a b) c=join a (join b c)
    apply Part.ext
    simp only [join,plus]
    ring
  add_zero a := by
    apply Part.ext
    change plus y a.val 0=a.val
    simp [plus]
  zero_add a := by
    apply Part.ext
    change plus y 0 a.val=a.val
    simp [plus]
  neg_add_cancel := join_opp
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem val_zero : (0:Part y).val=0 := rfl
theorem val_add (a b : Part y) : (a+b).val=plus y a.val b.val := rfl
theorem val_neg (a : Part y) : (-a).val= -a.val * Residues.inv a.val y := rfl

def weigh (y : A m) : Part y →+ Part (1:A m) where
  toFun a := ⟨y*a.val, by rw [map_mul,a.clean,mul_zero]⟩
  map_zero' := Part.ext (mul_zero _)
  map_add' a b := by
    apply Part.ext
    change y*(a+b).val=plus 1 (y*a.val) (y*b.val)
    rw [val_add,plus,plus,one_mul,mul_add,mul_assoc]

theorem weigh_val (a : Part y) : (weigh y a).val=y*a.val := rfl
end Part

end WilliamsSSE.Paper.Euler
end
