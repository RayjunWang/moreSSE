import Paper.FramedSession
import Paper.SessionPacket

/-!
# The binary channel replays through the prover and verifier
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical

open SSEID.Circuit.Encoding

theorem replay_channel (p : Params) (G : Generator p) (a : Vec p.endpointBits)
    (z : Vec p.n) (h : validBits p a z) (r : Draw p) :
    let t := (transcript p).symm (channel p G a z r)
    Executes p (publicOf p a) G (encode p (decodeWord p z) (valid p z)) r.1 r.2.1 r.2.2 t ∧
    review p (publicOf p a) G (frames p t) := by
  refine ⟨(executes_iff _ _ _ _ _ _ _ _).mpr ?_,(review_iff _ _ _ _).mpr
    (SSEID.Circuit.Encoding.completeness p G a z h r)⟩
  exact Equiv.apply_symm_apply _ _

theorem replay_enrollment (p : Params) (G : Generator p) (x : Vec p.m) (r : Draw p) :
    let a := publicBits p x
    let z := privateBits p x
    let t := (transcript p).symm (channel p G a z r)
    Executes p (publicOf p a) G (encode p (decodeWord p z) (valid p z)) r.1 r.2.1 r.2.2 t ∧
    review p (publicOf p a) G (frames p t) :=
  replay_channel p G _ _ (correct p x) r

end SSEID.Protocol.Wire.Framed
end
