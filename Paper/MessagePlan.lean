import Paper.MessageBranch

/-!
# Compilation of a verifier with a slot counter and retained header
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
variable {q : ∀ n, X n → Message (p n)}
variable {t : ∀ n, X n → Option (Fin 4 × Reply (p n))}

namespace PeerGates

theorem next (h : PeerGates I Q V) (hp : Scale p) (hq : Narrow Q)
    (hb : Gets S I b) (hm : Gets S (memory p Q) m) (hu : Gets S (msg p) q)
    (ht : Gets S (opt (Circuit.pair label (reply p))) t) :
    Gets S (memory p Q) (fun n x =>
      (liveNode (plan (V n (b n x))) (m n x)).next (q n x) (t n x)) := by
  have a := h.available_size hp hb hm
  have k := h.deliver_size hp hq hb hm hu ht (a.defaulted (vs_narrow hp) fun _ => 0)
  apply (Gets.ite (memory_narrow hp hq) a.tag k (h.idle_size hp hq hb hm)).congr
  intro n x
  simp only [liveNode,plan]
  cases available (V n (b n x)) (m n x) <;> rfl

theorem reads (h : PeerGates I Q V) (hp : Scale p) (hq : Narrow Q)
    (hb : Gets S I b) (hm : Gets S (memory p Q) m) :
    ReadsNode S p (memory p Q)
      (fun n x => liveNode (plan (V n (b n x))) (m n x)) := by
  constructor
  · exact h.string hp hb hm
  · intro T e u hu
    exact h.challenge hp (hb.during e) (hm.during e) hu
  · intro T e u y hu hy
    exact h.next hp hq (hb.during e) (hm.during e) hu hy

theorem compile (h : PeerGates I Q V) (hp : Scale p) (hq : Narrow Q) :
    Transitions.PlanGates I (memory p Q) (fun n x => plan (V n x)) := by
  apply Transitions.plan_iff.mpr
  intro Y T a ha
  constructor
  · intro U e u hu
    exact h.enable hp (ha.during e) hu
  · intro U e u hu
    exact h.skip hp hq (ha.during e) hu
  · intro U e u hu
    exact h.reads hp hq (ha.during e) hu

end PeerGates

end SSEID.Circuit.Messages
end
