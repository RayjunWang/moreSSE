import Paper.HistoryConsistency

/-!
# Reading back all slots and replaying the state transitions
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

variable {j : ℕ}

def inputs (v : Buffer p A B j) : List (Incoming p) :=
  List.ofFn fun i : Fin j => ((v.2 i.castSucc).map incoming).getD none

theorem inputs_length (v : Buffer p A B j) : (inputs v).length = j :=
  List.length_ofFn

theorem inputs_image (r : B) {l : List (Row p A)} (h : l.length = j) :
    inputs (image j r l) = l.map incoming := by
  apply List.ext_getElem
  · rw [inputs_length,List.length_map,h]
  intro i hi hl
  unfold inputs at hi ⊢
  rw [List.getElem_ofFn,complete r h,List.getElem_map]
  rfl

/-- A deterministic verifier can reproduce its entire state, including the
stored messages and intermediate states, from its start state and incoming
messages. The tape is preserved separately. -/
def Replays (V : Plan p A) (a : A) (r : B) (z : A × Buffer p A B j) : Prop :=
  let w := rebuild V a (inputs z.2)
  w.2.length = j ∧ z = (w.1,image j r w.2)

theorem replay_image {V : Plan p A} {a b : A} {l : List (Row p A)}
    (r : B) (h : l.length = j) (e : Good V a (b,l)) :
    Replays V a r (b,image j r l) := by
  unfold Replays
  change rebuild V a (l.map incoming) = (b,l) at e
  simp [inputs_image r h,e,h]

theorem Replays.tape {V : Plan p A} {a : A} {r : B} {z : A × Buffer p A B j}
    (h : Replays V a r z) : z.2.1 = r :=
  congrArg (fun w => w.2.1) h.2

end SSEID.Circuit.History
end
