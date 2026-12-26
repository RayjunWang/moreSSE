import Paper.PublicCopies

/-!
# A verifier with explicit public and auxiliary input

The program has no access to a witness. Each transition is required
to have polynomial circuit size on variable inputs. No restriction
on the choice of a true statement is needed by the simulator.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Privacy
open Rates Binding Codec Protocol Game
open scoped Classical
variable {A B : ℕ → Type} {u s w : ℕ → ℕ}
variable {Q : Ports A} {R : Ports B} {G : ∀ n, Generator (level n)}

def givenBits (u : ℕ → ℕ) := Circuit.pair (pairBits level) (raw u)

structure Verifier (u : ℕ → ℕ) (A B : ℕ → Type) where
  start : ∀ n, Given (level n) (u n) → B n → A n
  plan : ∀ n, Given (level n) (u n) → Plan (level n) (A n)

structure Cost (Q : Ports A) (R : Ports B) (V : Verifier u A B) : Prop where
  auxiliary : Poly u
  narrow : Narrow Q
  fair : Fair R
  init : Gets (Circuit.pair (givenBits u) R) Q (fun n x => V.start n x.1 x.2)
  step : ∀ {Y : ℕ → Type} {S : Ports Y} {a : ∀ n, Y n → Given (level n) (u n)},
    Gets S (givenBits u) a → ReadsPlan S level Q (fun n x => V.plan n (a n x))

def simulate (V : Verifier u A B) (G : ∀ n, Generator (level n)) (s : ℕ → ℕ)
    (n : ℕ) (x : Given (level n) (u n)) (b : B n × TrainingTape (level n) (s n)) :=
  simulator (V.plan n x) (Endpoint.unpack (level n) x.1) (G n) (s n) (V.start n x) b

def realView (V : Verifier u A B) (G : ∀ n, Generator (level n)) (s : ℕ → ℕ)
    (n : ℕ) (x : TrueCase (level n) (u n)) (b : B n × RealTape (level n) (s n)) : A n :=
  (V.plan n x.val.1).interact (Endpoint.unpack (level n) x.val.1.1) (G n)
    (encode (level n) x.val.2 x.property.2.1) (s n * (level n).rounds)
    b.2 (V.start n x.val.1 b.1)

theorem public_simulator [∀ n, Nonempty (B n)] {V : Verifier u A B}
    (hV : Cost Q R V) (hG : GenSize level G) (hs : Poly s) :
    Fair (Circuit.pair R (training level s)) ∧
    Gets (Circuit.pair (givenBits u) (Circuit.pair R (training level s))) (opt Q)
      (fun n x => simulate V G s n x.1 x.2) := by
  have : ∀ n, Nonempty (A n) := fun n =>
    ⟨V.start n (Classical.choice (inhabited (level n) (u n))).val.1 (Classical.choice (inferInstance : Nonempty (B n)))⟩
  have H := Gets.input (Circuit.pair (givenBits u) (Circuit.pair R (training level s)))
  have hx : Gets _ (Circuit.pair (pairBits level) (raw u)) _ := H.fst
  refine ⟨hV.fair.product ((levels.fair_batch levels.rounds).table (hs.mul levels.rounds)), ?_⟩
  exact simulator_size levels hG hs hV.narrow (hx.fst.unpack levels)
    (fun _ _ => unpack_fmt _ _) (hV.step H.fst)
    (init := fun n x => V.start n x.1) (fun _ hb => hV.init.comp (H.fst.paired hb)) H.snd

end SSEID.Circuit.Privacy
end
