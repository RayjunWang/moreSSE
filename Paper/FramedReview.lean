import Paper.FramedVerifier
import Paper.FramedStep

/-!
# Agreement of frame-by-frame verification with the packed transcript
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable (p : Params) (P : Public p) (G : Generator p)

abbrev Stream (p : Params) := Bits × (Fin p.rounds → Bits × Bits × Bits)

def frames (x : Transcript p) : Stream p :=
  (write (beginCode p) x.1,fun i =>
    (write (first p) (x.2 i).1,write challenge (x.2 i).2.1,write (reply p) (x.2 i).2.2))

def review (t : Stream p) : Prop :=
  format p P ∧ ∃ D, parse (beginCode p) t.1 = some D ∧
    ∀ i, packet p P G D (t.2 i).1 (t.2 i).2.1 (t.2 i).2.2

theorem review_iff (x : Vec p.sessionBits) :
    review p P G (frames p ((transcript p).symm x)) ↔ verifies p P G x := by
  simp only [review,frames,round_trip,Option.some.injEq,packet_iff,verifies]
  simp

end SSEID.Protocol.Wire.Framed
end
