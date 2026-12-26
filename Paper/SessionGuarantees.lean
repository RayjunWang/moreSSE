import Paper.SessionWordBound
import Paper.HistoryFramed

/-!
# The quantifiers of the two sequential security experiments
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.OneProtocol
open Rates Binding Codec Protocol
open scoped Classical
open Game Privacy History
open SSEID.Protocol.Wire.Framed
/-- The simulator receives the public input and auxiliary data.
Its circuit is fixed before the observer and the true instance. -/
def FullPrivacy (G : ∀ n, Generator (level n)) : Prop :=
  ∀ {A B : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, Nonempty (B n)] {Q : Ports A} {R : Ports B}
    {u s : ℕ → ℕ} (Z : Strategy u A B),
    Messages.VerifierGates Q R Z → Poly s →
    let W := withHistory (compiled Z) s
    let U := viewPorts (Messages.memory level Q) R s
    Fair (Circuit.pair R (training level s)) ∧
    Gets (Circuit.pair (givenBits u) (Circuit.pair R (training level s))) (opt U)
      (fun n x => Privacy.simulate W G s n x.1 x.2) ∧
    ∀ {w : ℕ → ℕ} {F : Observer u w (Full (Registers A) B s)}, Poly w →
      Efficient U F →
      ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ n (x : TrueCase (level n) (u n)),
        (advantage W G s F n x : ℝ) ≤ δ n

/-- The learner is measured by gates on individual binary messages.
The final honest verifier uses independent uniform randomness. -/
def Active (G : ∀ n, Generator (level n)) : Prop :=
  ∀ {s : ℕ → ℕ}, Poly s → ∀ (E : ∀ n, Scenario (level n))
    (Q : Ports fun n => (E n).A) (R : Ports fun n => (E n).R),
    Messages.ScenarioGates E Q R →
    Negligible (fun n => (probability (E n) (G n) (s n) : ℝ))

theorem full_privacy {G : ∀ n, Generator (level n)} (h : Encoding.Result G) :
    FullPrivacy G := by
  intro A B fa fb hb Q R u s Z hz hs
  exact framed_view Z h hz hs

end SSEID.Circuit.OneProtocol
end
