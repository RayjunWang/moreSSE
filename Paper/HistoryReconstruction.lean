import Paper.HistoryExact

/-!
# Reconstructing a verifier's record from the messages it received
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

/-- Neither the header nor the challenge is supplied by the input to replay. -/
abbrev Incoming (p : Params) := Option (Message p × Option (Reply p))

def incoming (r : Row p A) : Incoming p :=
  r.2.map fun t => (t.2.1,t.2.2.map Prod.snd)

variable (V : Plan p A)

def append (r : Incoming p) (w : A × List (Row p A)) : A × List (Row p A) :=
  match V.step w.1 with
  | .inl b => (b,(w.1,none) :: w.2)
  | .inr v =>
    match r with
    | none => w
    | some (m,y) =>
      let t := (v.ask m).bind (fun e => y.map (fun b => (e,b)))
      (v.next m t,(w.1,some (v.D,m,t)) :: w.2)

/-- The newest row comes first, so the right fold executes the earliest
transition first. -/
def rebuild (a : A) (r : List (Incoming p)) := r.foldr (append V) (a,[])

def Good (a : A) (w : A × List (Row p A)) :=
  rebuild V a (w.2.map incoming) = w

theorem empty (a : A) : Good V a (a,[]) := rfl

variable {V} {a b d : A} {l : List (Row p A)} {v : Node p A}

theorem Good.silent (h : Good V a (b,l)) (e : V.step b = .inl d) :
    Good V a (d,(b,none) :: l) := by
  change rebuild V a (l.map incoming) = (b,l) at h
  change rebuild V a (((b,none) :: l).map incoming) = _
  rw [List.map_cons,rebuild,List.foldr_cons]
  unfold rebuild at h
  rw [h]
  simp [append,e]

theorem Good.keep (h : Good V a (b,l)) (e : V.step b = .inr v) (u : Frame p) :
    Good V a ((note v (fun h r => r :: h) b l).retain u) := by
  change rebuild V a (l.map incoming) = (b,l) at h
  rw [received]
  unfold Good
  dsimp only
  rw [List.map_cons,rebuild,List.foldr_cons]
  unfold rebuild at h
  rw [h]
  simp only [append,e,incoming,Option.map_some,Node.retain]
  cases v.ask u.1 <;> rfl

end SSEID.Circuit.History
end
