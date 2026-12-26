import Paper.FramedTraining
import Paper.IdentificationResult

/-!
# Impersonation probability for the framed experiment
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical

open SSEID.Circuit Rates

theorem active {G : ∀ n, Generator (level n)} (h : Identification G)
    {s : ℕ → ℕ} (hs : Poly s) (E : ∀ n, Scenario (level n))
    (Q : Ports fun n => Memory (level n) (E n).A) (R : Ports fun n => (E n).R)
    (cost : ActiveCost (fun n => trialPlan (E n)) Q R) :
    Negligible (fun n => (probability (E n) (G n) (s n) : ℝ)) := by
  simp only [probability_eq]
  exact h.active s hs _ Q R cost

/-- One public generator for the binary identification theorem and all
efficient framed verifiers and claimants. -/
theorem framed_identification (w : Encoding.BitHypothesis) :
    ∃ G, Encoding.Result G ∧
      ∀ {s : ℕ → ℕ}, Poly s → ∀ (E : ∀ n, Scenario (level n))
        (Q : Ports fun n => Memory (level n) (E n).A) (R : Ports fun n => (E n).R),
        ActiveCost (fun n => trialPlan (E n)) Q R →
        Negligible (fun n => (probability (E n) (G n) (s n) : ℝ)) := by
  obtain ⟨G,h⟩ := Encoding.result w
  exact ⟨G,h,fun hs E Q R e => active h.identification hs E Q R e⟩

end SSEID.Protocol.Wire.Framed
end
