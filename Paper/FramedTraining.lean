import Paper.FramedPrivacy
import Paper.FramedAccept

/-!
# One retained transcript from training to fresh authentication
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical

structure Scenario (p : Params) where
  A : Type
  R : Type
  [state : Fintype A]
  [tape : Fintype R]
  [inh : Nonempty R]
  init : Public p → R → A
  train : Public p → Peer p A
  claim : Public p → Claimant p (Memory p A)

attribute [instance] Scenario.state Scenario.tape Scenario.inh

variable {p : Params} (E : Scenario p) (G : Generator p) (s : ℕ)

def trialPlan : Attempt p where
  A := Memory p E.A
  R := E.R
  C := ⟨fun P => plan (E.train P),fun P => typed (E.claim P)⟩
  init P r := restart p (E.init P r)

/-- Uniform enrollment and initial tape, independent honest coins for
each learning slot, then independent header and challenges in fresh. -/
def probability : ℚ :=
  avg fun r : Enrollment.Seed p =>
    let P := Adversary.publicKey p r
    avg fun b => avg fun t =>
      fresh (E.claim P) P G
        (run (E.train P) P G (Adversary.secret p r)
          (s*p.rounds) t (restart p (E.init P b)))

theorem probability_eq :
    probability E G s = (trialPlan E).win G s := by
  refine avg_congr fun r => avg_congr fun b => ?_
  simp only [fresh_eq,run_law]
  rfl

end SSEID.Protocol.Wire.Framed
end
