import Paper.FramedFields

/-!
# One honest session with a local emission and a single reply at each round
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical

variable (p : Params)

/-- The round number belongs to the framing. Only emit consumes local coins. -/
inductive Event
  | start (x : Bits)
  | emit (c : Coins p)
  | ask (i : ℕ) (x : Bits)
  | missing

inductive State
  | initial
  | ready (D : VerifierString p) (i : ℕ)
  | pending (D : VerifierString p) (i : ℕ) (a : Trio (Opening p))
  | closed

def stop : State p × Option Bits := (.closed,none)

def after (D : VerifierString p) (i : ℕ) : State p :=
  if i+1 < p.rounds then .ready D (i+1) else .closed

def beginCode : VerifierString p ≃ Vec (p.k+p.viewBits-1) := Equiv.refl _

variable (P : Public p) (G : Generator p) (x : Share p)

def step : State p → Event p → State p × Option Bits
  | .initial,.start v =>
    match parse (beginCode p) v with
    | none => stop p
    | some D => (.ready D 0,none)
  | .ready D i,.emit c =>
    if i < p.rounds then
      let a := openings p x c
      (.pending D i a,some (write (first p) (message p P G D a)))
    else stop p
  | .pending D i a,.ask j v =>
    if j = i then
      match parse challenge v with
      | none => stop p
      | some e => (after p D i,some (write (reply p) (select (position e) a)))
    else stop p
  | _,_ => stop p

end SSEID.Protocol.Wire.Framed
end
