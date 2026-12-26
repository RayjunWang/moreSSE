import Paper.HistorySimulator
import Paper.IdentificationResult

/-!
# Auxiliary-input zero knowledge of the full verifier view
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
open Game Privacy
variable {A B : ℕ → Type} {Q : Ports A} {R : Ports B}
variable {u s : ℕ → ℕ} {G : ∀ n, Generator (level n)}

variable [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]

/-- Only the cost of the original verifier is assumed. The test sees its initial
coins, the row at every slot, and its final state. Both real and simulated
views also carry a record for each silent slot. -/
theorem full_view (h : AuxiliaryPrivacy G) (V : Verifier u A B)
    (hv : Cost Q R V) (hs : Poly s) :
    Fair (Circuit.pair R (training level s)) ∧
    Gets (Circuit.pair (givenBits u) (Circuit.pair R (training level s)))
      (opt (viewPorts Q R s))
      (fun n x => simulate (withHistory V s) G s n x.1 x.2) ∧
    ∀ {w : ℕ → ℕ} {F : Observer u w (Full A B s)}, Poly w →
      Efficient (viewPorts Q R s) F →
      ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ n (x : TrueCase (level n) (u n)),
        (advantage (withHistory V s) G s F n x : ℝ) ≤ δ n :=
  h (cost hv hs) hs

end SSEID.Circuit.History
end
