import Paper.MessagePrivacy
import Paper.MessageClaimant
import Paper.FramedActive
import Paper.TransitionActive

/-!
# Identification for circuits operating on individual messages
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Messages
open Rates Binding Codec Protocol
open scoped Classical
open SSEID.Protocol.Wire.Framed

structure ScenarioGates (E : ∀ n, Scenario (level n))
    (Q : Ports fun n => (E n).A) (R : Ports fun n => (E n).R) : Prop where
  narrow : Narrow Q
  fair : Fair R
  init : Gets (Circuit.pair (pairBits level) R) Q
    (fun n x => (E n).init (Endpoint.unpack (level n) x.1) x.2)
  peer : PeerGates (pairBits level) Q
    (fun n k => (E n).train (Endpoint.unpack (level n) k))
  claim : ClaimantGates (pairBits level) (memory level Q)
    (fun n k => (E n).claim (Endpoint.unpack (level n) k))

theorem scenario {E : ∀ n, Scenario (level n)}
    {Q : Ports fun n => (E n).A} {R : Ports fun n => (E n).R}
    (h : ScenarioGates E Q R) :
    ActiveCost (fun n => trialPlan (E n)) (memory level Q) R := by
  have : ∀ n, Nonempty (Memory (level n) (E n).A) :=
    ActiveCost.inhabitants (fun n => trialPlan (E n))
  have hq := memory_narrow levels h.narrow
  exact (Transitions.active_iff levels).mp ⟨hq,h.fair,restart_gates level h.init,
    h.peer.compile levels h.narrow,h.claim.compile levels hq⟩

/-- The same generator supplies the privacy statement via `sequential`.
No estimate on the size of the compiled plan is supplied as a premise. -/
theorem identification (w : Encoding.BitHypothesis) :
    ∃ G, Encoding.Result G ∧
      ∀ {s : ℕ → ℕ}, Poly s → ∀ (E : ∀ n, Scenario (level n))
        (Q : Ports fun n => (E n).A) (R : Ports fun n => (E n).R),
        ScenarioGates E Q R →
        Negligible (fun n => (probability (E n) (G n) (s n) : ℝ)) := by
  obtain ⟨G,h⟩ := Encoding.result w
  exact ⟨G,h,fun hs E Q R e =>
    active h.identification hs E (memory level Q) R (scenario e)⟩

end SSEID.Circuit.Messages
end
