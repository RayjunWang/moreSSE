import Paper.TransitionPlan
import Paper.PublicPlan

/-!
# The verifier cost predicate is equivalent to gates for each transition
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Transitions
open Rates Binding Codec Protocol
open scoped Classical

open Privacy

variable {A B : ℕ → Type} {u : ℕ → ℕ} {Q : Ports A} {R : Ports B}

structure VerifierGates (Q : Ports A) (R : Ports B) (V : Verifier u A B) : Prop where
  auxiliary : Poly u
  narrow : Narrow Q
  fair : Fair R
  init : Gets (Circuit.pair (givenBits u) R) Q (fun n x => V.start n x.1 x.2)
  plan : PlanGates (givenBits u) Q V.plan

theorem verifier_iff {V : Verifier u A B} :
    VerifierGates Q R V ↔ Cost Q R V :=
  ⟨fun h => ⟨h.auxiliary,h.narrow,h.fair,h.init,plan_iff.mp h.plan⟩,
   fun h => ⟨h.auxiliary,h.narrow,h.fair,h.init,plan_iff.mpr h.step⟩⟩

end SSEID.Circuit.Transitions
end
