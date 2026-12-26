import Paper.TransitionPlan
import Paper.TransitionProver
import Paper.TransitionKey
import Paper.WordCircuit

/-!
# The active cost predicate is equivalent to gates for each transition
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Transitions
open Rates Binding Codec Protocol
open scoped Classical

variable {p : ℕ → Params}

structure ActiveGates (E : ∀ n, Attempt (p n))
    (Q : Ports fun n => (E n).A) (R : Ports fun n => (E n).R) : Prop where
  narrow : Narrow Q
  fair : Fair R
  init : Gets (Circuit.pair (pairBits p) R) Q
    (fun n x => (E n).init (Endpoint.unpack (p n) x.1) x.2)
  plan : PlanGates (pairBits p) Q
    (fun n k => (E n).C.train (Endpoint.unpack (p n) k))
  finalStage : ProverGates (pairBits p) Q
    (fun n k => (E n).C.finalStage (Endpoint.unpack (p n) k))

theorem active_iff (hp : Scale p) {E : ∀ n, Attempt (p n)}
    {Q : Ports fun n => (E n).A} {R : Ports fun n => (E n).R} :
    ActiveGates E Q R ↔ ActiveCost E Q R := by
  constructor
  · intro h
    refine ⟨h.narrow,h.fair,h.init,?_,?_⟩
    · intro X S P hP hf
      exact plan_iff.mp h.plan (key_gates hp hP hf)
    · intro X S P hP hf
      exact prover_iff.mp h.finalStage (key_gates hp hP hf)
  · intro h
    refine ⟨h.narrow,h.fair,h.init,plan_iff.mpr ?_,prover_iff.mpr ?_⟩
    · intro X S k hk
      exact h.plan (hk.unpack hp) (fun _ _ => unpack_fmt _ _)
    · intro X S k hk
      exact h.finalStage (hk.unpack hp) (fun _ _ => unpack_fmt _ _)

end SSEID.Circuit.Transitions
end
