import Paper.FramedOnce
import Paper.Tapes

/-!
# Retained verifier state and sequential sessions
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical

/-- A deterministic verifier after fixing its random tape. A contains the
tape, the auxiliary input and any retained messages and local data.
An invalid header takes the reject branch. The challenge is issued after
the first message is seen. An invalid challenge produces no reply. -/
structure Peer (p : Params) (A : Type) where
  header : A → Option Bits
  reject : A → A
  ask : A → Fin p.rounds → Bits → Option (ℕ × Bits)
  keep : A → Fin p.rounds → Bits → Option Bits → A

/-- The public state, current slot and header. A terminated session
contributes silent slots up to the next session boundary. -/
abbrev Memory (p : Params) (A : Type) :=
  A × Fin p.rounds × Option (VerifierString p)

def firstSlot (p : Params) : Fin p.rounds :=
  ⟨0,by unfold Params.rounds Params.tau; omega⟩

variable {p : Params} {A : Type}

def restart (p : Params) (a : A) : Memory p A := (a,firstSlot p,none)

def advanceSlot (p : Params) (i : Fin p.rounds) (a : A)
    (d : Option (VerifierString p)) : Memory p A :=
  if h : i.val+1 < p.rounds then (a,⟨i.val+1,h⟩,d) else restart p a

def idle (V : Peer p A) (m : Memory p A) : Memory p A :=
  advanceSlot p m.2.1 (if m.2.1.val = 0 then V.reject m.1 else m.1) none

def remember (p : Params) : State p → Option (VerifierString p)
  | .ready D _ => some D
  | _ => none

theorem forget_last (i : Fin p.rounds) (a : A) (D : VerifierString p) :
    advanceSlot p i a (remember p (after p D i.val)) = advanceSlot p i a (some D) := by
  by_cases h : i.val+1 < p.rounds <;> simp [after,advanceSlot,remember,h]

end SSEID.Protocol.Wire.Framed
end
