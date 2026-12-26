import Paper.StackSimulation

/-! # From the two abstract stacks to two actual binary stacks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}
variable {M H : X → ℕ} {p : Term}
open Nat (pair)
open ShortLag (digits)

def aux (m : ℕ) (a : Snap) := pair m (pair a.env a.value)
def decoded (i j : ℕ) := Snap.mk i j.unpair.2.unpair.1 j.unpair.2.unpair.2
def stores (m : ℕ) (a : Snap) := [a.control,aux m a]

@[simp] theorem decode_aux {m : ℕ} {a : Snap} : decoded a.control (aux m a)=a := by
  simp [decoded,aux]

/-- A type indexing all possible calls of the interpreter loop.
Its fields are used only to prove the space bound on the two encoded stacks. -/
structure Live (M H : X → ℕ) where
  x : X
  i : ℕ
  s : List ℕ
  e : List ℕ
  v : ℕ
  control : Low (M x) (i::s)
  env : Low (M x) e
  value : v≤M x
  room : (i::s).length+e.length≤H x

def Live.now (r : Live M H) := picture (r.i::r.s) r.e r.v
def Live.later (r : Live M H) := step (M r.x) r.now

def inputs (M H : X → ℕ) : List (Live M H → ℕ) :=
  [fun r => r.now.control,fun r => aux (M r.x) r.now]

def outputs (M H : X → ℕ) : List (Live M H → ℕ) :=
  [fun r => r.later.control,fun r => aux (M r.x) r.later]

theorem Walk.trail {a b : Snap} {x : X} (h : Walk (M x) (H x) a b) :
    Trail Live.x (inputs M H) (outputs M H) x (stores (M x) a) (stores (M x) b) := by
  induction h with
  | idle => exact .stop _
  | join _ _ r t => exact r.join t
  | @one u i s e v next c d w z =>
    subst u
    let y : Live M H := ⟨x,i,s,e,v,c,d,w,z⟩
    refine .take (f:=Live.x) (u:=inputs M H) (v:=outputs M H) y rfl ?_ (.stop _)
    exact (pack_pos i s).ne'

end Bit

end WilliamsSSE.Paper.Machine
end
