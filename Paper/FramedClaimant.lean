import Paper.FramedEarly
import Paper.FramedReview

/-!
# A claimant sending optional strings of arbitrary lengths
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical

/-- After fixing its tape the claimant first sees the verifier's
header. Its answer can depend on all retained state and the challenge. -/
structure Claimant (p : Params) (A : Type) where
  start : Bits → A → A
  send : A → Option Bits
  respond : A → Bits → Option (Bits × A)

variable {p : Params} {A : Type} (C : Claimant p A)
variable (P : Public p) (G : Generator p) (D : VerifierString p)

def typed : Prover p A where
  start d a := C.start (write (beginCode p) d) a
  send a := (C.send a).bind (parse (first p))
  answer a e := (C.respond a (write challenge e)).bind
    fun t => (parse (reply p) t.1).map (fun r => (r,t.2))

/-- The sum and format checks precede the challenge. -/
def checkStep (a : A) (e : Fin 4) : Option A :=
  match (C.send a).bind (screen p) with
  | none => none
  | some m =>
    match C.respond a (write challenge e) with
    | none => none
    | some t =>
      match parse (reply p) t.1 with
      | none => none
      | some r => if checks p P G D m (position e) r then some t.2 else none

theorem check_eq (a : A) (e : Fin 4) :
    checkStep C P G D a e = ((typed C).accepted P G D a e).map Prod.snd := by
  rw [← early_eq]
  simp only [early,typed,checkStep]
  cases C.send a with
  | none => rfl
  | some u =>
    simp only [Option.bind_some,screen]
    cases parse (first p) u with
    | none => rfl
    | some m =>
      by_cases h : sumOk p m
      · simp only [Option.bind_some,if_pos h]
        cases C.respond a (write challenge e) with
        | none => rfl
        | some t =>
          simp only [Option.bind_some]
          cases parse (reply p) t.1 with
          | none => rfl
          | some r =>
            simp only [Option.map_some]
            split <;> rfl
      simp only [Option.bind_some,if_neg h]
      rfl

end SSEID.Protocol.Wire.Framed
end
