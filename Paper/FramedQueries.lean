import Paper.FramedSchedule

/-!
# Compiling a potentially invalid challenge
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable {A : Type} {p : Params} (V : Peer p A)
variable (P : Public p) (G : Generator p) (x : Share p)
def readQuery (i : ℕ) : Option (ℕ × Bits) → Option (Fin 4)
  | none => none
  | some t => if t.1 = i then parse challenge t.2 else none

def deliver (m : Memory p A) (D : VerifierString p) (b : Bits)
    (t : Option (Fin 4 × Reply p)) : Memory p A :=
  advanceSlot p m.2.1
    (V.keep m.1 m.2.1 b (t.map fun a => write (reply p) a.2))
    (t.map (fun _ => D))

def received (m : Memory p A) (b : Bits) (t : State p × Option Bits) : Memory p A :=
  advanceSlot p m.2.1 (V.keep m.1 m.2.1 b t.2) (remember p t.1)

theorem read_out (m : Memory p A) (D : VerifierString p) (a : Trio (Opening p))
    (b : Bits) (q : Option (ℕ × Bits)) :
    received V m b
      (step p P G x (.pending D m.2.1.val a) (request p q)) =
      deliver V m D b ((readQuery m.2.1.val q).map
        fun e => (e,select (position e) a)) := by
  cases q with
  | none => rfl
  | some q =>
    rcases q with ⟨j,v⟩
    by_cases h : j = m.2.1.val
    · subst j
      simp only [request,readQuery,step]
      cases parse challenge v with
      | none => rfl
      | some e => exact forget_last _ _ _
    simp only [request,readQuery,step,if_neg h]
    rfl

end SSEID.Protocol.Wire.Framed
end
