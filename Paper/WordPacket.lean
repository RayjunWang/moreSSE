import Paper.Identification

/-!
# Fixed-width factor words in the order of Section 22.4
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

abbrev Packet (p : Params) := Fin (p.h+1) → Bool → BMat p

def bits (p : Params) : Packet p ≃ Vec p.n :=
  let row := fields p.d (field p.b)
  let sq := fields p.d row
  castWidth (fields (p.h+1) (block finTwoEquiv.symm sq)) (by
    rw [Params.h_succ, Params.n]; ring)

def forget (p : Params) (v : Packet p) : Word p := fun m s i j => (v m s i j).val

def pack (p : Params) (z : Word p) (h : validWidth p z) : Packet p :=
  fun m s i j => ⟨z m s i j, h m s i j⟩

def decodeWord (p : Params) (x : Vec p.n) : Word p :=
  forget p ((bits p).symm x)

def encodeWord (p : Params) (z : Word p) (h : validWidth p z) : Vec p.n :=
  bits p (pack p z h)

theorem valid (p : Params) (x : Vec p.n) : validWidth p (decodeWord p x) :=
  fun m s i j => ((bits p).symm x m s i j).isLt

theorem decode_encode (p : Params) (z : Word p) (h : validWidth p z) :
    decodeWord p (encodeWord p z h) = z := by
  unfold decodeWord encodeWord
  rw [Equiv.symm_apply_apply]
  rfl

def bounded (p : Params) : {z : Word p // validWidth p z} ≃ Vec p.n where
  toFun z := encodeWord p z.val z.property
  invFun x := ⟨decodeWord p x, valid p x⟩
  left_inv z := Subtype.ext (decode_encode p z.val z.property)
  right_inv x := by
    change bits p (pack p (decodeWord p x) _) = x
    have e : pack p (decodeWord p x) (valid p x) = (bits p).symm x := by
      funext m s i j
      exact Fin.ext rfl
    exact (congrArg (bits p) e).trans ((bits p).apply_symm_apply x)

end SSEID.Circuit.Encoding
end
