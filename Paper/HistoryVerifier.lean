import Paper.HistoryNodeSize
import Paper.PublicPrivacy

/-!
# The verifier retaining its entire interaction automatically
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
open Game Privacy
variable {A B : ℕ → Type} {Q : Ports A} {R : Ports B}
variable {u s : ℕ → ℕ} {G : ∀ n, Generator (level n)}

abbrev Full (A B : ℕ → Type) (s : ℕ → ℕ) (n : ℕ) :=
  A n × Buffer (level n) (A n) (B n) (Sessions level s n)

def withHistory (V : Verifier u A B) (s : ℕ → ℕ) : Verifier u (Full A B s) B where
  start n x r := (V.start n x r,image (Sessions level s n) r [])
  plan n x := recorded (V.plan n x) (B n) (Sessions level s n)

def viewPorts (Q : Ports A) (R : Ports B) (s : ℕ → ℕ) : Ports (Full A B s) :=
  state level Q R (Sessions level s)

theorem cost {V : Verifier u A B} (h : Cost Q R V) (hs : Poly s) :
    Cost (viewPorts Q R s) R (withHistory V s) where
  auxiliary := h.auxiliary
  narrow := state_narrow levels h.narrow h.fair (hs.mul levels.rounds)
  fair := h.fair
  init := init_gates level (Sessions level s) h.init
    (Gets.input (Circuit.pair (givenBits u) R)).snd
  step := fun {_ _ _} ha =>
    recorded_plan levels h.narrow h.fair (hs.mul levels.rounds) (h.step ha)

theorem rich_real (V : Verifier u A B) (G : ∀ n, Generator (level n)) (s : ℕ → ℕ)
    (n : ℕ) (x : TrueCase (level n) (u n)) (t : B n × RealTape (level n) (s n)) :
    ∃ l : List (Row (level n) (A n)), l.length = Sessions level s n ∧
      (collect (V.plan n x.val.1)).interact (Endpoint.unpack (level n) x.val.1.1)
        (G n) (encode (level n) x.val.2 x.property.2.1) (Sessions level s n) t.2
        (V.start n x.val.1 t.1,[]) = (realView V G s n x t,l) ∧
      realView (withHistory V s) G s n x t =
        (realView V G s n x t,image (Sessions level s n) t.1 l) :=
  real _ _ _ _ _ _ _ _

end SSEID.Circuit.History
end
