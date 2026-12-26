import Paper.MessagePayload
import Paper.FramedPeer
import Paper.HonestCircuit

/-!
# Wire widths and layouts of the four fields
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Messages
open Rates Binding Codec Protocol
open scoped Classical
open SSEID.Protocol.Wire.Framed

def headWidth (p : ℕ → Params) := fun n => (p n).k + (p n).viewBits - 1
def firstWidth (p : ℕ → Params) := fun n => 3*(p n).k + 3*(p n).q*(p n).w
def lastWidth (p : ℕ → Params) := fun n => 2*((p n).viewBits + (p n).tau)

variable {p : ℕ → Params}

theorem head_width (hp : Scale p) : Poly (headWidth p) := hp.verifier

theorem first_width (hp : Scale p) : Poly (firstWidth p) :=
  ((poly_const 3).mul hp.k).add (((poly_const 3).mul hp.q).mul hp.w)

theorem last_width (hp : Scale p) : Poly (lastWidth p) :=
  (poly_const 2).mul (hp.view.add hp.tau)

theorem vs_narrow (hp : Scale p) : Narrow (vs p) := narrow_raw hp.verifier

theorem head_layout (p : ℕ → Params) (n : ℕ) :
    Layout (vs p n) (beginCode (p n)) := Layout.refl _

theorem query_layout (n : ℕ) :
    Layout (label n) Protocol.Wire.challenge := field_layout 2

def memory (p : ℕ → Params) {A : ℕ → Type} (Q : Ports A) :
    Ports (fun n => Memory (p n) (A n)) :=
  Circuit.pair Q (Circuit.pair (indicator (fun n => Fin (p n).rounds)) (opt (vs p)))

theorem memory_narrow (hp : Scale p) {A : ℕ → Type} {Q : Ports A} (h : Narrow Q) :
    Narrow (memory p Q) :=
  h.duo ((narrow_indicator (poly_fin hp.rounds)).duo (vs_narrow hp).opt)

end SSEID.Circuit.Messages
end
