import Paper.MessageSizes
import Paper.FramedClaimant
import Paper.TransitionProver

/-!
# Prover circuits for sending and receiving individual strings
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Messages
open Rates Binding Codec Protocol
open scoped Classical
open SSEID.Protocol.Wire.Framed
variable {X A B : ℕ → Type} {p : ℕ → Params} {I : Ports B} {Q : Ports A}
variable {C : ∀ n, B n → Claimant (p n) (A n)} {S : Ports X}
variable {b : ∀ n, X n → B n} {a : ∀ n, X n → A n}

structure ClaimantGates (I : Ports B) (Q : Ports A)
    (C : ∀ n, B n → Claimant (p n) (A n)) : Prop where
  start : Gets (Circuit.pair (Circuit.pair I (raw (headWidth p))) Q) Q
    (fun n x => (C n x.1.1).start (List.ofFn x.1.2) x.2)
  send : Gets (Circuit.pair I Q) (opt (payload (firstWidth p)))
    (fun n x => (C n x.1).send x.2)
  respond : Gets (Circuit.pair (Circuit.pair I Q) (raw fun _ => 2))
    (opt (Circuit.pair (payload (lastWidth p)) Q))
    (fun n x => (C n x.1.1).respond x.1.2 (List.ofFn x.2))

namespace ClaimantGates

theorem start_size (h : ClaimantGates I Q C)
    (hb : Gets S I b) (ha : Gets S Q a) {d : ∀ n, X n → VerifierString (p n)}
    (hd : Gets S (vs p) d) :
    Gets S Q (fun n x => (typed (C n (b n x))).start (d n x) (a n x)) :=
  h.start.comp ((hb.paired (hd.serialize (head_layout p))).paired ha)

theorem send_size (h : ClaimantGates I Q C) (hp : Scale p)
    (hb : Gets S I b) (ha : Gets S Q a) :
    Gets S (opt (msg p)) (fun n x => (typed (C n (b n x))).send (a n x)) := by
  simp only [typed]
  apply (h.send.comp (hb.paired ha)).bind (payload_narrow (first_width hp)) hp.narrow_msg
  exact fun _ hf => parse_gates (msg_layout p) hp.narrow_msg hf

theorem answer_size [∀ n, Nonempty (A n)] (h : ClaimantGates I Q C)
    (hp : Scale p) (hq : Narrow Q) (hb : Gets S I b) (ha : Gets S Q a)
    {e : ∀ n, X n → Fin 4} (he : Gets S label e) :
    Gets S (opt (Circuit.pair (reply p) Q))
      (fun n x => (typed (C n (b n x))).answer (a n x) (e n x)) := by
  have hf := h.respond.comp ((hb.paired ha).paired (he.serialize query_layout))
  simp only [typed]
  apply hf.bind ((payload_narrow (last_width hp)).duo hq) (hp.narrow_reply.duo hq)
  intro g hg
  apply (parse_gates (reply_layout p) hp.narrow_reply hg.fst).map hp.narrow_reply
    (hp.narrow_reply.duo hq)
  exact fun _ hr => hr.paired hg.snd

theorem compile [∀ n, Nonempty (A n)] (h : ClaimantGates I Q C)
    (hp : Scale p) (hq : Narrow Q) :
    Transitions.ProverGates I Q (fun n x => typed (C n x)) := by
  apply Transitions.prover_iff.mpr
  intro Y T z hz
  constructor
  · intro U e u d hd hu
    exact h.start_size (hz.during e) hu hd
  · intro U e u hu
    exact h.send_size hp (hz.during e) hu
  · intro U e u f hu hf
    exact h.answer_size hp hq (hz.during e) hu hf

end ClaimantGates

end SSEID.Circuit.Messages
end
