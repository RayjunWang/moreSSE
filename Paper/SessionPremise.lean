import Paper.SessionWordCheck
import Paper.SessionGates

/-!
# Agreement with the exact enrollment experiment
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.OneProtocol
open Rates Binding Codec Protocol
open scoped Classical
open Game Encoding
/-- All coins of enrollment and of the test circuit are independent.
The tested relation is the primitive recursive matrix checker. -/
def checkProbability (p : Params) {r : ℕ}
    (C : Vec p.endpointBits → Vec r → Vec p.n) : ℚ :=
  avg fun x : Vec p.m =>
    avg fun u : Vec r => hit (Checked p (publicBits p x) (C (publicBits p x) u))

theorem same_probability (p : Params) {r : ℕ}
    (C : Vec p.endpointBits → Vec r → Vec p.n) :
    checkProbability p C = issuedBits p C := by
  unfold checkProbability issuedBits
  apply avg_congr
  intro x
  apply avg_congr
  intro u
  unfold Checked
  rw [checked_bits]

/-- The premise on a proposed word checked directly against the two
enrolled matrices. The circuit outputs only a fixed-width packet. -/
def Premise : Prop :=
  ∀ w : ℕ → ℕ, Poly w →
    ∀ C : ∀ n, Vec (level n).endpointBits → Vec (w n) → Vec (level n).n,
      Gets (Circuit.pair inputs (raw w)) words (fun n x => C n x.1 x.2) →
      Negligible (fun n => (checkProbability (level n) (C n) : ℝ))

theorem premise_iff : Premise ↔ BitHypothesis := by
  unfold Premise BitHypothesis
  simp_rw [same_probability]
  rfl

end SSEID.Circuit.OneProtocol
end
