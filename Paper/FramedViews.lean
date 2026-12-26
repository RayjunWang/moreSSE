import Paper.FramedSimulation
import Paper.PublicPrivacy

/-!
# A verifier family acting on individual bit strings
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
open SSEID.Circuit Rates
variable {A B : ℕ → Type} {u s w : ℕ → ℕ}
abbrev Registers (A : ℕ → Type) (n : ℕ) := Memory (level n) (A n)

structure Strategy (u : ℕ → ℕ) (A B : ℕ → Type) where
  start : ∀ n, Privacy.Given (level n) (u n) → B n → A n
  peer : ∀ n, Privacy.Given (level n) (u n) → Peer (level n) (A n)

variable (Z : Strategy u A B) (G : ∀ n, Generator (level n)) (s : ℕ → ℕ)

def compiled : Privacy.Verifier u (Registers A) B where
  start n y t := restart (level n) (Z.start n y t)
  plan n y := plan (Z.peer n y)

def realOutput (n : ℕ) (y : Privacy.TrueCase (level n) (u n))
    (t : B n × RealTape (level n) (s n)) : Registers A n :=
  run (Z.peer n y.val.1) (Endpoint.unpack (level n) y.val.1.1) (G n)
    (encode (level n) y.val.2 y.property.2.1) (s n * (level n).rounds) t.2
    (restart _ (Z.start n y.val.1 t.1))

def simulatedOutput (n : ℕ) (y : Privacy.Given (level n) (u n))
    (t : B n × TrainingTape (level n) (s n)) : Option (Registers A n) :=
  simulate (Z.peer n y) (Endpoint.unpack (level n) y.1) (G n)
    (level n).rounds (s n * (level n).rounds) t.2 (restart _ (Z.start n y t.1))

theorem real_output (n : ℕ) (y : Privacy.TrueCase (level n) (u n))
    (t : B n × RealTape (level n) (s n)) :
    realOutput Z G s n y t = Privacy.realView (compiled Z) G s n y t :=
  run_eq _ _ _ _ _ _ _

theorem simulated_output (n : ℕ) (y : Privacy.Given (level n) (u n))
    (t : B n × TrainingTape (level n) (s n)) :
    simulatedOutput Z G s n y t = Privacy.simulate (compiled Z) G s n y t :=
  simulate_eq _ _ _ _ _ _ _

end SSEID.Protocol.Wire.Framed
end
