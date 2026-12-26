import Paper.FramedPeer

/-!
# Starting a session or using its retained header
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable {A : Type} {p : Params} (V : Peer p A)
variable (P : Public p) (G : Generator p) (x : Share p)
def introEvent (p : Params) : Option Bits → Event p
  | none => .missing
  | some b => .start b

def request (p : Params) : Option (ℕ × Bits) → Event p
  | none => .missing
  | some t => .ask t.1 t.2

def startState (m : Memory p A) : State p :=
  if m.2.1.val = 0 then
    (step p P G x .initial (introEvent p (V.header m.1))).1
  else match m.2.2 with
    | none => .closed
    | some d => .ready d m.2.1.val

def available (m : Memory p A) : Option (VerifierString p) :=
  if m.2.1.val = 0 then (V.header m.1).bind (parse (beginCode p)) else m.2.2

theorem setup (m : Memory p A) :
    startState V P G x m = match available V m with
      | none => .closed
      | some d => .ready d m.2.1.val := by
  unfold startState available
  by_cases h : m.2.1.val = 0
  · rw [if_pos h,if_pos h,h]
    cases V.header m.1 with
    | none => rfl
    | some b =>
      simp only [introEvent,step,Option.bind_some]
      cases parse (beginCode p) b <;> rfl
  rw [if_neg h,if_neg h]

def tick (m : Memory p A) (c : Coins p) : Memory p A :=
  let s := step p P G x (startState V P G x m) (.emit c)
  match s.2 with
  | none => idle V m
  | some b =>
    let t := step p P G x s.1 (request p (V.ask m.1 m.2.1 b))
    advanceSlot p m.2.1 (V.keep m.1 m.2.1 b t.2) (remember p t.1)

end SSEID.Protocol.Wire.Framed
end
