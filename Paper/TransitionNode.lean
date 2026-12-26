import Paper.NodeCircuit

/-!
# Uncurried circuits for one challenge and one state update
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Transitions
open Rates Binding Codec Protocol
open scoped Classical
variable {X A : ℕ → Type} {p : ℕ → Params} {I : Ports X} {Q : Ports A}

/-- The inputs are independent wires for a context, a message and an optional opening.
On a silent step the totalized node uses a fixed string and declines the challenge. -/
structure NodeGates (I : Ports X) (Q : Ports A)
    (N : ∀ n, X n → Node (p n) (A n)) : Prop where
  string : Gets I (vs p) (fun n x => (N n x).D)
  ask : Gets (Circuit.pair I (msg p)) (opt label)
    (fun n x => (N n x.1).ask x.2)
  next : Gets (Circuit.pair (Circuit.pair I (msg p))
    (opt (Circuit.pair label (reply p)))) Q
    (fun n x => (N n x.1.1).next x.1.2 x.2)

def NodeOn (I : Ports X) (Q : Ports A) (N : ∀ n, X n → Node (p n) (A n)) :=
  ∀ {Y : ℕ → Type} {S : Ports Y} {a : ∀ n, Y n → X n}, Gets S I a →
    ReadsNode S p Q (fun n x => N n (a n x))

theorem node_iff {N : ∀ n, X n → Node (p n) (A n)} :
    NodeGates I Q N ↔ NodeOn I Q N := by
  constructor
  · intro h Y S a ha
    exact {
      string := h.string.comp ha
      ask := fun {_} e {_} hu => h.ask.comp ((ha.during e).paired hu)
      next := fun {_} e {_ _} hu hv => h.next.comp (((ha.during e).paired hu).paired hv) }
  · intro h
    have a := Gets.input (Circuit.pair I (msg p))
    have b := Gets.input (Circuit.pair (Circuit.pair I (msg p))
      (opt (Circuit.pair label (reply p))))
    exact {
      string := (h (Gets.input I)).string
      ask := (h a.fst).ask (Easy.given fun _ => Set.Subset.rfl) a.snd
      next := (h b.fst.fst).next (Easy.given fun _ => Set.Subset.rfl) b.fst.snd b.snd }

end SSEID.Circuit.Transitions
end
