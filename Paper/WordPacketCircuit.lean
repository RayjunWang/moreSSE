import Paper.WordPacketLayout

/-!
# Polynomial circuit costs of both encodings
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

variable {X : ℕ → Type} {S : Ports X} {p : ℕ → Params}

theorem decode_size {f : ∀ n, X n → Vec (p n).n}
    (hf : Gets S (raw fun n => (p n).n) f) :
    Gets S (wordBits p) (fun n x => decodeWord (p n) (f n x)) :=
  packet_iff.mp (hf.deserialize (packet_layout p))

theorem encode_size {f : ∀ n, X n → Word (p n)}
    (hf : Gets S (wordBits p) f) (h : ∀ n x, validWidth (p n) (f n x)) :
    Gets S (raw fun n => (p n).n) (fun n x => encodeWord (p n) (f n x) (h n x)) := by
  have q : Gets S (packetBits p) (fun n x => pack (p n) (f n x) (h n x)) :=
    packet_iff.mpr hf
  exact q.serialize (packet_layout p)

end SSEID.Circuit.Encoding
end
