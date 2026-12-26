import Paper.BitPremise

/-!
# Complete key generation on binary strings
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

def privateBits (p : Params) (x : Vec p.m) : Vec p.n :=
  let r := (Codec.seed p).symm x
  encodeWord p (Enrollment.witness p r) (key_statement p r).2.1

theorem correct (p : Params) (x : Vec p.m) :
    validBits p (publicBits p x) (privateBits p x) := by
  unfold validBits publicBits privateBits
  dsimp only
  rw [Equiv.symm_apply_apply, Endpoint.unpack_pair]
  erw [decode_encode]
  exact key_statement p _

theorem key_size :
    Gets (raw fun n => (level n).m)
      (Circuit.pair (raw fun n => (level n).endpointBits) (raw fun n => (level n).n))
      (fun n x => (publicBits (level n) x, privateBits (level n) x)) :=
  bit_enrollment_size.paired (encode_size (enrollment levels).snd
    (fun n x => (key_statement (level n) ((Codec.seed (level n)).symm x)).2.1))

end SSEID.Circuit.Encoding
end
