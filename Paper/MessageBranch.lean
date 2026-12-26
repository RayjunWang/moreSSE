import Paper.MessageRound
import Paper.TransitionPlan

/-!
# Circuits at the branch between silent and live rounds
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

namespace PeerGates

theorem enable (h : PeerGates I Q V) (hp : Scale p)
    (hb : Gets S I b) (hm : Gets S (memory p Q) m) :
    Test S (fun n x => ((plan (V n (b n x))).step (m n x)).isLeft = true) := by
  apply (h.available_size hp hb hm).tag.neg.congr
  intro n x
  simp only [plan]
  cases available (V n (b n x)) (m n x) <;> simp

theorem skip (h : PeerGates I Q V) (hp : Scale p) (hq : Narrow Q)
    (hb : Gets S I b) (hm : Gets S (memory p Q) m) :
    Gets S (memory p Q) (fun n x => silent (plan (V n (b n x))) (m n x)) := by
  apply (Gets.ite (memory_narrow hp hq) (h.available_size hp hb hm).tag hm
    (h.idle_size hp hq hb hm)).congr
  intro n x
  simp only [silent,plan]
  cases available (V n (b n x)) (m n x) <;> rfl

theorem string (h : PeerGates I Q V) (hp : Scale p)
    (hb : Gets S I b) (hm : Gets S (memory p Q) m) :
    Gets S (vs p) (fun n x => (liveNode (plan (V n (b n x))) (m n x)).D) := by
  apply ((h.available_size hp hb hm).defaulted (vs_narrow hp) fun _ => 0).congr
  intro n x
  simp only [liveNode,plan]
  cases available (V n (b n x)) (m n x) <;> rfl

theorem challenge (h : PeerGates I Q V) (hp : Scale p)
    (hb : Gets S I b) (hm : Gets S (memory p Q) m)
    {q : ∀ n, X n → Message (p n)} (hu : Gets S (msg p) q) :
    Gets S (opt label)
      (fun n x => (liveNode (plan (V n (b n x))) (m n x)).ask (q n x)) := by
  apply (Gets.ite narrow_label.opt (h.available_size hp hb hm).tag
    (h.ask_size hp hb hm hu) (Gets.fixed fun _ => none)).congr
  intro n x
  simp only [liveNode,plan]
  cases available (V n (b n x)) (m n x) <;> rfl

end PeerGates

end SSEID.Circuit.Messages
end
