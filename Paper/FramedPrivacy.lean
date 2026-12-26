import Paper.FramedViews

/-!
# Auxiliary-input privacy for the message-level simulation
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
open SSEID.Circuit Rates
variable {A B : ℕ → Type} {u s w : ℕ → ℕ}
variable [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]
variable {Q : Ports (Registers A)} {R : Ports B}
variable {G : ∀ n, Generator (level n)}

/-- The cost assumption is on the verifier's operations and retained
registers. Real and simulated experiments both use the list-of-bits
interface, including malformed packets, silent slots and restarts. -/
theorem privacy (h : Privacy.AuxiliaryPrivacy G) (Z : Strategy u A B)
    (hz : Privacy.Cost Q R (compiled Z)) (hs : Poly s) :
    Fair (Circuit.pair R (training level s)) ∧
    Gets (Circuit.pair (Privacy.givenBits u) (Circuit.pair R (training level s))) (opt Q)
      (fun n x => simulatedOutput Z G s n x.1 x.2) ∧
    ∀ {w : ℕ → ℕ} {F : Privacy.Observer u w (Registers A)}, Poly w → Privacy.Efficient Q F →
      ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ n (y : Privacy.TrueCase (level n) (u n)),
        ((|avg (fun t => Privacy.evaluate F n y.val.1 (some (realOutput Z G s n y t))) -
          avg (fun t => Privacy.evaluate F n y.val.1 (simulatedOutput Z G s n y.val.1 t))| :
            ℚ) : ℝ) ≤ δ n := by
  obtain ⟨fair,small,adv⟩ := h hz hs
  refine ⟨fair,?_,?_⟩
  · simp only [simulated_output]
    exact small
  intro w F hw he
  simp only [real_output,simulated_output]
  exact adv hw he

end SSEID.Protocol.Wire.Framed
end
