import Paper.HistoryPublic
import Paper.HistoryPrivacy
import Paper.MessageActive

/-!
# Full views for a verifier operating on individual binary messages
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
open Game Privacy
variable {A B : ℕ → Type} {Q : Ports A} {R : Ports B}
variable {u s : ℕ → ℕ} {G : ∀ n, Generator (level n)}

open SSEID.Protocol.Wire.Framed

variable (Z : Strategy u A B) (g : ∀ n, Generator (level n)) (k : ℕ → ℕ)
variable (n : ℕ)

theorem framed_real (x : TrueCase (level n) (u n)) (t : B n × RealTape (level n) (k n)) :
    let W := compiled Z
    let y := realView (withHistory W k) g k n x t
    y.1 = realOutput Z g k n x t ∧
      Replays (W.plan n x.val.1) (W.start n x.val.1 t.1) t.1 y := by
  rw [real_output]
  exact real_replays (compiled Z) g k n x t

theorem framed_sim (x : Given (level n) (u n))
    (t : B n × TrainingTape (level n) (k n)) :
    let W := compiled Z
    let y := Privacy.simulate (withHistory W k) g k n x t
    y.map Prod.fst = simulatedOutput Z g k n x t ∧
      ∀ z, y = some z → Replays (W.plan n x) (W.start n x t.1) t.1 z := by
  rw [simulated_output]
  exact ⟨sim_forget (compiled Z) g k n x t,
    fun z h => (sim_replays (compiled Z) g k n x t z h).2⟩

variable [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]

theorem framed_view (h : Encoding.Result G) (hz : Messages.VerifierGates Q R Z)
    (hs : Poly s) :
    let W := withHistory (compiled Z) s
    let U := viewPorts (Messages.memory level Q) R s
    Fair (Circuit.pair R (training level s)) ∧
    Gets (Circuit.pair (givenBits u) (Circuit.pair R (training level s))) (opt U)
      (fun n x => Privacy.simulate W G s n x.1 x.2) ∧
    ∀ {w : ℕ → ℕ} {F : Observer u w (Full (Registers A) B s)}, Poly w →
      Efficient U F →
      ∃ δ : ℕ → ℝ, Negligible δ ∧ ∀ n (x : TrueCase (level n) (u n)),
        (advantage W G s F n x : ℝ) ≤ δ n :=
  full_view h.auxiliary (compiled Z) (Messages.verifier hz) hs

end SSEID.Circuit.History
end
