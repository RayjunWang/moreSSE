import Paper.MessageRegisters
import Paper.MessageAddress
import Paper.FramedNode

/-!
# The four operations of a verifier on individual messages
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Messages
open Rates Binding Codec Protocol
open scoped Classical
open SSEID.Protocol.Wire.Framed
variable {X A B : ℕ → Type} {p : ℕ → Params} {I : Ports B} {Q : Ports A}
variable {V : ∀ n, B n → Peer (p n) (A n)} {S : Ports X}
variable {b : ∀ n, X n → B n} {m : ∀ n, X n → Memory (p n) (A n)}

def askPorts (p : ℕ → Params) (I : Ports B) (Q : Ports A) :=
  Circuit.pair (Circuit.pair (Circuit.pair I Q) (indicator fun n => Fin (p n).rounds))
    (raw (firstWidth p))

/-- Incoming honest fields have their prescribed widths. No circuit bound is
required for the verifier's behavior on other incoming lengths. Outgoing
fields may have any length and include the length test seen by the receiver. -/
structure PeerGates (I : Ports B) (Q : Ports A)
    (V : ∀ n, B n → Peer (p n) (A n)) : Prop where
  header : Gets (Circuit.pair I Q) (opt (payload (headWidth p)))
    (fun n x => (V n x.1).header x.2)
  reject : Gets (Circuit.pair I Q) Q (fun n x => (V n x.1).reject x.2)
  ask : Gets (askPorts p I Q) (opt (requestPorts p))
    (fun n x => (V n x.1.1.1).ask x.1.1.2 x.1.2 (List.ofFn x.2))
  keep : Gets (Circuit.pair (askPorts p I Q) (opt (raw (lastWidth p)))) Q
    (fun n x => (V n x.1.1.1.1).keep x.1.1.1.2 x.1.1.2 (List.ofFn x.1.2) (x.2.map List.ofFn))

namespace PeerGates

theorem available_size (h : PeerGates I Q V) (hp : Scale p)
    (hb : Gets S I b) (hm : Gets S (memory p Q) m) :
    Gets S (opt (vs p)) (fun n x => available (V n (b n x)) (m n x)) := by
  unfold available
  apply Gets.ite (vs_narrow hp).opt (at_start hm) _ hm.snd.snd
  apply (h.header.comp (hb.paired hm.fst)).bind (payload_narrow (head_width hp))
    (vs_narrow hp)
  exact fun _ ht => parse_gates (head_layout p) (vs_narrow hp) ht

theorem idle_size (h : PeerGates I Q V) (hp : Scale p) (hq : Narrow Q)
    (hb : Gets S I b) (hm : Gets S (memory p Q) m) :
    Gets S (memory p Q) (fun n x => idle (V n (b n x)) (m n x)) := by
  unfold idle
  exact advance_gates hp hq hm.snd.fst
    (Gets.ite hq (at_start hm) (h.reject.comp (hb.paired hm.fst)) hm.fst)
    (Gets.fixed fun _ => none)

end PeerGates

end SSEID.Circuit.Messages
end
