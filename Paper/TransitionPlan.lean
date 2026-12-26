import Paper.TransitionNode
import Paper.PlanCircuit

/-!
# Ordinary gate families for a learning plan
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Transitions
open Rates Binding Codec Protocol
open scoped Classical
variable {X A : ℕ → Type} {p : ℕ → Params} {I : Ports X} {Q : Ports A}

structure PlanGates (I : Ports X) (Q : Ports A)
    (V : ∀ n, X n → Plan (p n) (A n)) : Prop where
  enable : Test (Circuit.pair I Q) (fun n x => ((V n x.1).step x.2).isLeft = true)
  skip : Gets (Circuit.pair I Q) Q (fun n x => silent (V n x.1) x.2)
  node : NodeGates (Circuit.pair I Q) Q (fun n x => liveNode (V n x.1) x.2)

def PlanOn (I : Ports X) (Q : Ports A) (V : ∀ n, X n → Plan (p n) (A n)) :=
  ∀ {Y : ℕ → Type} {S : Ports Y} {a : ∀ n, Y n → X n}, Gets S I a →
    ReadsPlan S p Q (fun n x => V n (a n x))

private theorem test_wire {Y : ℕ → Type} {S : Ports Y} {a : ∀ n, Y n → X n}
    {P : ∀ n, X n → Prop} (h : Test I P) (ha : Gets S I a) :
    Test S (fun n x => P n (a n x)) := by
  unfold Test at *
  exact (h.pull a).during ha

theorem plan_iff {V : ∀ n, X n → Plan (p n) (A n)} :
    PlanGates I Q V ↔ PlanOn I Q V := by
  constructor
  · intro h Y S a ha
    constructor
    · intro T e u hu
      exact test_wire h.enable ((ha.during e).paired hu)
    · intro T e u hu
      exact h.skip.comp ((ha.during e).paired hu)
    · intro T e u hu
      exact node_iff.mp h.node ((ha.during e).paired hu)
  · intro h
    have a := Gets.input (Circuit.pair I Q)
    have g := h a.fst
    refine ⟨g.enable (Easy.given fun _ => Set.Subset.rfl) a.snd,
      g.skip (Easy.given fun _ => Set.Subset.rfl) a.snd, node_iff.mpr ?_⟩
    intro Y S b hb
    exact (h hb.fst).node (Easy.given fun _ => Set.Subset.rfl) hb.snd

end SSEID.Circuit.Transitions
end
