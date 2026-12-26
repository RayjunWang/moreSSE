import Paper.PaddedCircuit
import Paper.Privacy

/-!
# Circuits for the honest parties and the complete session transcript
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Codec Binding Protocol
open scoped Classical

def packet (p : ℕ → Params) := Circuit.pair (msg p) (Circuit.pair label (reply p))
def transcript (p : ℕ → Params) := Circuit.pair (vs p) (tape (Rounds p) (packet p))

theorem transcript_layout (p : ℕ → Params) (n : ℕ) :
    Layout (transcript p n) (Protocol.Wire.transcript (p n)) := by
  have h := (msg_layout p n).prod ((field_layout 2).prod (reply_layout p n))
  exact ((Layout.refl _).prod (h.vector (Equiv.refl (Fin (p n).rounds)))).cast
    (by unfold Params.sessionBits; ring)

variable {A : ℕ → Type} {p : ℕ → Params} {S : Ports A}
variable {z : ∀ n, A n → Word (p n)}

theorem Gets.encodeWord (hp : Scale p) (hz : Gets S (wordBits p) z)
    (hb : ∀ n x, validWidth (p n) (z n x)) :
    Gets S (share p) (fun n x => encode (p n) (z n x) (hb n x)) := by
  apply array hp.index
  intro i
  let b := fun n => (p n).b
  let v (n : ℕ) (x : A n) : Enrollment.Field (b n) :=
    ⟨z n x (i n).1 (i n).2.1 (i n).2.2.1 (i n).2.2.2.1,hb n x _ _ _ _⟩
  have hv : Gets S (finBits b) v :=
    via_iff.mpr (((hz.item fun n => (i n).1).item fun n => (i n).2.1).entryAt
      (fun n => (i n).2.2.1) (fun n => (i n).2.2.2.1))
  have hf : Gets S (raw b) (fun n x => field (b n) (v n x)) :=
    hv.serialize (e:=fun n => field (b n)) (fun n => field_layout (b n))
  have hi := hf.rawAt (fun n => (i n).2.2.2.2)
  exact (hi.rval.nresize hp.w (fun _ _ => ZMod.val_lt _)).ofNatR

variable {P : ∀ n, A n → Public (p n)} {D : ∀ n, A n → VerifierString (p n)}
variable {G : ∀ n, Generator (p n)}

scoped instance roundsNe (p : Params) : NeZero p.rounds := ⟨(rounds_pos p).ne'⟩

theorem Session.honestTranscript (C : Session S p G P D) (hz : Gets S (wordBits p) z)
    (hb : ∀ n x, validWidth (p n) (z n x))
    {c : ∀ n, A n → Fin (p n).rounds → Coins (p n)}
    {l : ∀ n, A n → Fin (p n).rounds → Fin 4}
    (hc : Gets S (tape (Rounds p) (coins p)) c) (hl : Gets S (tape (Rounds p) label) l) :
    Gets S (raw (fun n => (p n).sessionBits)) (fun n x =>
      Protocol.Wire.exchange (p n) (P n x) (G n) (D n x)
        (encode (p n) (z n x) (hb n x)) (c n x) (l n x)) := by
  unfold Protocol.Wire.exchange
  apply Gets.serialize (transcript_layout p)
  apply Gets.paired C.string
  apply Gets.array (poly_fin C.scale.rounds)
  intro i
  have h := C.exchange (hz.encodeWord C.scale hb) (hc.item i) (hl.item i)
  exact h.fst.paired ((hl.item i).paired h.snd)

theorem Session.checkPacket (C : Session S p G P D)
    {m : ∀ n, A n → Message (p n)} {l : ∀ n, A n → Fin 4} {a : ∀ n, A n → Reply (p n)}
    (hm : Gets S (msg p) m) (hl : Gets S label l) (ha : Gets S (reply p) a) :
    Test S (fun n x => checks (p n) (P n x) (G n) (D n x)
      (m n x) (position (l n x)) (a n x)) := by
  apply (Test.some (J:=fun _ => Fin 4) (P:=fun n x i =>
    l n x = i ∧ checks (p n) (P n x) (G n) (D n x) (m n x) (position i) (a n x))
    (poly_const (Fintype.card (Fin 4))) (fun i =>
      (hl.labelEq (Gets.fixed i)).and (C.verify hm ha (fun n => position (i n))))).congr
  intro n x
  simp

theorem checkTranscript (hp : Scale p) (hg : GenSize p G)
    (hk : Gets S (pub p) P) (hfmt : ∀ n x, format (p n) (P n x))
    {u : ∀ n, A n → Vec (p n).sessionBits}
    (hu : Gets S (raw (fun n => (p n).sessionBits)) u) :
    Test S (fun n x => Protocol.Wire.verifies (p n) (P n x) (G n) (u n x)) := by
  have ht := hu.deserialize (transcript_layout p)
  have h : Session S p G P (fun n x => ((Protocol.Wire.transcript (p n)).symm (u n x)).1) :=
    ⟨hp,hg,hk,hfmt,ht.fst⟩
  unfold Protocol.Wire.verifies
  apply Test.and
  · exact (Test.const (fun _ => True)).congr fun n x => iff_of_true trivial (hfmt n x)
  · apply Test.all (poly_fin hp.rounds)
    intro i
    have ha := ht.snd.item i
    exact h.checkPacket ha.fst ha.snd.fst ha.snd.snd

end SSEID.Circuit
end
