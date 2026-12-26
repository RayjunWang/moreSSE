import Paper.HeadInput

/-! # Finite local control with one read-only input and several work tapes -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

abbrev Work (k : ℕ) := Fin (k+1) → Tape
abbrev Visible (k : ℕ) := Fin (k+1) → Symbol
abbrev Edit (k : ℕ) := Option (Fin (k+1) × Symbol × Motion)
abbrev Move (Q : Type) (k : ℕ) := Q × Bool × Edit k

def view (w : Work k) : Visible k := fun i => (w i).read

def change (w : Work k) : Edit k → Work k
  | none => w
  | some (i,b,d) => Function.update w i ((w i).step b d)

structure Frame (Q : Type) (k : ℕ) where
  state : Q
  input : List Bool
  work : Work k

/-- The unread suffix records a one-way input head. Only its first symbol (or the
endmarker) is passed to the transition table. Each work head sees one symbol. -/
structure Program (Q : Type) (k : ℕ) where
  entry : Q
  transition : Q → Option Bool → Visible k → Option (Move Q k)
  answer : Q → Bool

def Frame.execute (p : Frame Q k) (u : Move Q k) : Frame Q k :=
  ⟨u.1,if u.2.1 then p.input.tail else p.input,change p.work u.2.2⟩

def Program.step (D : Program Q k) (p : Frame Q k) :=
  (D.transition p.state p.input.head? (view p.work)).map p.execute

def Program.start (D : Program Q k) (v : List Bool) : Frame Q k :=
  ⟨D.entry,v,fun _ => origin⟩

def Inside (s : ℕ) (w : Work k) := ∀ i, (w i).pos < s

inductive Path (D : Program Q k) (s : ℕ) : ℕ → Frame Q k → Frame Q k → Prop
  | nil {p} (h : Inside s p.work) : Path D s 0 p p
  | cons {p q r : Frame Q k} {t} (h : Inside s p.work)
      (e : D.step p = some q) (w : Path D s t q r) : Path D s (t+1) p r

variable {D : Program Q k} {p q r : Frame Q k}

theorem Path.join (h : Path D s n p q) (g : Path D s m q r) : Path D s (n+m) p r := by
  induction h with
  | nil => rwa [zero_add]
  | cons u b _ ih =>
    rw [Nat.succ_add]
    exact .cons u b (ih g)

theorem Path.one (e : D.step p = some q) (h : Inside s p.work) (g : Inside s q.work) :
    Path D s 1 p q := .cons h e (.nil g)

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
