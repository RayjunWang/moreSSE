import Paper.ReplyCircuit

/-!
# Ordinary gate families for the fresh authentication session
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Transitions
open Rates Binding Codec Protocol
open scoped Classical
variable {X A : ℕ → Type} {p : ℕ → Params} {I : Ports X} {Q : Ports A}

structure ProverGates (I : Ports X) (Q : Ports A)
    (C : ∀ n, X n → Prover (p n) (A n)) : Prop where
  start : Gets (Circuit.pair (Circuit.pair I (vs p)) Q) Q
    (fun n x => (C n x.1.1).start x.1.2 x.2)
  send : Gets (Circuit.pair I Q) (opt (msg p))
    (fun n x => (C n x.1).send x.2)
  answer : Gets (Circuit.pair (Circuit.pair I Q) label) (opt (Circuit.pair (reply p) Q))
    (fun n x => (C n x.1.1).answer x.1.2 x.2)

def ProverOn (I : Ports X) (Q : Ports A) (C : ∀ n, X n → Prover (p n) (A n)) :=
  ∀ {Y : ℕ → Type} {S : Ports Y} {a : ∀ n, Y n → X n}, Gets S I a →
    ReadsProver S p Q (fun n x => C n (a n x))

theorem prover_iff {C : ∀ n, X n → Prover (p n) (A n)} :
    ProverGates I Q C ↔ ProverOn I Q C := by
  constructor
  · intro h Y S a ha
    constructor
    · intro T e u d hd hu
      exact h.start.comp (((ha.during e).paired hd).paired hu)
    · intro T e u hu
      exact h.send.comp ((ha.during e).paired hu)
    · intro T e u l hu hl
      exact h.answer.comp (((ha.during e).paired hu).paired hl)
  · intro h
    have a := Gets.input (Circuit.pair (Circuit.pair I (vs p)) Q)
    have b := Gets.input (Circuit.pair I Q)
    have c := Gets.input (Circuit.pair (Circuit.pair I Q) label)
    exact {
      start := (h a.fst.fst).start (Easy.given fun _ => Set.Subset.rfl) a.fst.snd a.snd
      send := (h b.fst).send (Easy.given fun _ => Set.Subset.rfl) b.snd
      answer := (h c.fst.fst).answer (Easy.given fun _ => Set.Subset.rfl) c.fst.snd c.snd }

end SSEID.Circuit.Transitions
end
