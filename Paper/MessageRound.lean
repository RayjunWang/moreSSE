import Paper.MessagePeer

/-!
# Supplying a verifier with the honest binary messages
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
variable {D : ∀ n, X n → VerifierString (p n)} {q : ∀ n, X n → Message (p n)}
variable {t : ∀ n, X n → Option (Fin 4 × Reply (p n))}

namespace PeerGates

theorem ask_inputs (hb : Gets S I b) (hm : Gets S (memory p Q) m)
    (hu : Gets S (msg p) q) :
    Gets S (askPorts p I Q) (fun n x => (((b n x,(m n x).1),(m n x).2.1),
      Protocol.Wire.first (p n) (q n x))) :=
  ((hb.paired hm.fst).paired hm.snd.fst).paired (hu.serialize (msg_layout p))

theorem ask_size (h : PeerGates I Q V) (hp : Scale p)
    (hb : Gets S I b) (hm : Gets S (memory p Q) m) (hu : Gets S (msg p) q) :
    Gets S (opt label) (fun n x => readQuery (m n x).2.1.val
      ((V n (b n x)).ask (m n x).1 (m n x).2.1
        (write (Protocol.Wire.first (p n)) (q n x)))) :=
  query_gates hp hm.snd.fst (h.ask.comp (ask_inputs hb hm hu))

theorem response_size (hp : Scale p)
    (ht : Gets S (opt (Circuit.pair label (reply p))) t) :
    Gets S (opt (raw (lastWidth p)))
      (fun n x => (t n x).map (fun a => Protocol.Wire.reply (p n) a.2)) := by
  apply ht.map (narrow_label.duo hp.narrow_reply) (narrow_raw (last_width hp))
  intro u hu
  exact hu.snd.serialize (e:=fun n => Protocol.Wire.reply (p n)) (reply_layout p)

theorem deliver_size (h : PeerGates I Q V) (hp : Scale p) (hq : Narrow Q)
    (hb : Gets S I b) (hm : Gets S (memory p Q) m)
    (hu : Gets S (msg p) q) (ht : Gets S (opt (Circuit.pair label (reply p))) t)
    (hD : Gets S (vs p) D) :
    Gets S (memory p Q) (fun n x => deliver (V n (b n x)) (m n x) (D n x)
      (write (Protocol.Wire.first (p n)) (q n x)) (t n x)) := by
  have hn := narrow_label.duo hp.narrow_reply
  unfold deliver
  apply advance_gates hp hq hm.snd.fst
  · have hbits := response_size hp ht
    apply (h.keep.comp ((ask_inputs hb hm hu).paired hbits)).congr
    intro n x
    cases t n x <;> rfl
  · apply ht.map hn (vs_narrow hp)
    exact fun _ _ => hD

end PeerGates

end SSEID.Circuit.Messages
end
