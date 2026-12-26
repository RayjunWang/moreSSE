import Paper.FramedReview
import Paper.FramedPacket

/-!
# No ambiguity and the exact length of a session
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical

variable (p : Params)

def size (s : Stream p) : ℕ :=
  s.1.length + ∑ i, ((s.2 i).1.length + (s.2 i).2.1.length + (s.2 i).2.2.length)

theorem length_exact (t : Transcript p) : size p (frames p t) = p.sessionBits := by
  simp [size,frames,width,Params.sessionBits]

theorem frames_injective : Function.Injective (frames p) := by
  intro a b e
  have q := Prod.mk.inj e
  refine Prod.ext (write_injective (beginCode p) q.1) (funext fun i => ?_)
  have u := Prod.mk.inj (congrFun q.2 i)
  have v := Prod.mk.inj u.2
  exact Prod.ext (write_injective (first p) u.1)
    (Prod.ext (write_injective challenge v.1) (write_injective (reply p) v.2))

end SSEID.Protocol.Wire.Framed
end
