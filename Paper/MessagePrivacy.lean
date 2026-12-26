import Paper.MessagePlan
import Paper.TransitionPrivacy
import Paper.FramedPrivacy

/-!
# Cost and privacy for efficient binary message verifiers
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Messages
open Rates Binding Codec Protocol
open scoped Classical
open SSEID.Protocol.Wire.Framed

open Game

variable {A B : ℕ → Type} {u s : ℕ → ℕ} {Q : Ports A} {R : Ports B}

structure VerifierGates (Q : Ports A) (R : Ports B) (Z : Strategy u A B) : Prop where
  auxiliary : Poly u
  narrow : Narrow Q
  fair : Fair R
  start : Gets (Circuit.pair (Privacy.givenBits u) R) Q
    (fun n x => Z.start n x.1 x.2)
  peer : PeerGates (Privacy.givenBits u) Q Z.peer

theorem verifier {Z : Strategy u A B} (h : VerifierGates Q R Z) :
    Privacy.Cost (memory level Q) R (compiled Z) :=
  Transitions.verifier_iff.mp ⟨h.auxiliary,memory_narrow levels h.narrow,h.fair,
    restart_gates level h.start, h.peer.compile levels h.narrow⟩

variable [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]
variable {G : ∀ n, Generator (level n)}

/-- The simulator and the real experiment use the same public input.
The test may inspect the retained state, round number, header and its own coins. -/
theorem sequential (h : Privacy.AuxiliaryPrivacy G) (Z : Strategy u A B)
    (hz : VerifierGates Q R Z) (hs : Poly s) :
    Fair (Circuit.pair R (training level s)) ∧
    Gets (Circuit.pair (Privacy.givenBits u) (Circuit.pair R (training level s)))
      (opt (memory level Q)) (fun n x => simulatedOutput Z G s n x.1 x.2) ∧
    ∀ {w : ℕ → ℕ} {F : Privacy.Observer u w (Registers A)}, Poly w →
      Privacy.Efficient (memory level Q) F →
      ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ n (y : Privacy.TrueCase (level n) (u n)),
        ((|avg (fun t => Privacy.evaluate F n y.val.1 (some (realOutput Z G s n y t))) -
          avg (fun t => Privacy.evaluate F n y.val.1 (simulatedOutput Z G s n y.val.1 t))| :
            ℚ) : ℝ) ≤ δ n :=
  privacy h Z (verifier hz) hs

end SSEID.Circuit.Messages
end
