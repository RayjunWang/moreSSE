import Paper.OrderCorrespondence

/-! # The opposite convention for multiplication of right multipliers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open WilliamsSSE.Order Corner
variable {E : Type} [Ring E] {Λ : Subring E} {e f x y z : E}

variable (a : Central Λ z)

theorem whole (a : Central Λ z) : Object Λ z 1 := ⟨a.comm,Λ.one_mem,one_mul 1⟩

def readUnit (g : Loop (whole a)) : (ringAt a)ˣ :=
  ⟨⟨g.val.forward,g.val.start⟩,⟨g.val.back,g.val.finish⟩,
    Subtype.ext g.val.left, Subtype.ext g.val.right⟩

def writeUnit (v : (ringAt a)ˣ) : Loop (whole a) :=
  ⟨⟨v.val.val,v.inv.val,⟨one_mul _,mul_one _⟩,⟨one_mul _,mul_one _⟩,
    congrArg Subtype.val v.val_inv,congrArg Subtype.val v.inv_val,
    v.val.property,v.inv.property⟩⟩

theorem read_write (v : (ringAt a)ˣ) : readUnit a (writeUnit a v)=v :=
  Units.ext rfl

theorem write_read (g : Loop (whole a)) : writeUnit a (readUnit a g) = g :=
  Loop.ext rfl

theorem read_mul (g h : Loop (whole a)) : readUnit a (g*h) = readUnit a h * readUnit a g :=
  Units.ext rfl

def units : Loop (whole a) ≃* (ringAt a)ˣ where
  toFun g := (readUnit a g)⁻¹
  invFun v := writeUnit a v⁻¹
  left_inv g := by simp only [inv_inv,write_read]
  right_inv v := by simp only [read_write,inv_inv]
  map_mul' g h := by rw [read_mul,mul_inv_rev]

end WilliamsSSE.Paper.OrderLocalization
end
