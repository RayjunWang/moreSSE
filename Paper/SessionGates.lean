import Paper.SessionPacket

/-!
# Polynomial-size circuits for a full exchange on variable key and word
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

variable {G : ∀ n, Generator (level n)}

def inputs := raw (fun n => (level n).endpointBits)
def words := raw (fun n => (level n).n)
def outcomes := raw (fun n => (level n).sessionBits)

def devices := Circuit.pair inputs (Circuit.pair words (drawBits level))

theorem verifier_size (hG : GenSize level G) :
    Test (Circuit.pair inputs outcomes) (fun n x => accepts (level n) (G n) x.1 x.2) := by
  have h := Gets.input (Circuit.pair inputs outcomes)
  have q := h.fst.deserialize (endpoints_layout level)
  exact checkTranscript levels hG (q.unpack levels) (fun _ _ => unpack_fmt _ _) h.snd

theorem exchange_size (hG : GenSize level G) :
    Gets devices outcomes (fun n x => channel (level n) (G n) x.1 x.2.1 x.2.2) := by
  have h := Gets.input devices
  have q := h.fst.deserialize (endpoints_layout level)
  have C : Session devices level G (fun n x => publicOf (level n) x.1)
      (fun _ x => x.2.2.1) :=
    ⟨levels, hG, q.unpack levels, fun _ _ => unpack_fmt _ _, h.snd.snd.fst⟩
  exact C.honestTranscript (decode_size (p:=level) h.snd.fst)
    (fun _ _ => valid _ _) h.snd.snd.snd.fst h.snd.snd.snd.snd

end SSEID.Circuit.Encoding
end
