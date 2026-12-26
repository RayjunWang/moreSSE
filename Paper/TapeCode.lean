import Paper.RegisterSize

/-! # Programs operating on individual digits of binary stacks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit

inductive Peek
  | nonempty | odd | more | even
  deriving DecidableEq

def Peek.eval : Peek → ℕ → Bool
  | .nonempty, x => decide (x≠0)
  | .odd, x => decide (x%2=1)
  | .more, x => decide (1<x)
  | .even, x => decide (x%2=0)

inductive Cmd
  | skip
  | push (i : ℕ) (b : Bool)
  | pop (i : ℕ)
  | seq (p q : Cmd)
  | branch (i : ℕ) (e : Peek) (p q : Cmd)
  | loop (i : ℕ) (e : Peek) (p : Cmd)
  deriving DecidableEq

def get (s : List ℕ) (i : ℕ) := s[i]?.getD 0

def top (b : Bool) (x : ℕ) := 2*x+b.toNat

/-- Only a push can require more space. Pad makes implicit final empty
stacks explicit for the duration of a subroutine. -/
inductive Exec (m : ℕ) : Cmd → List ℕ → List ℕ → Prop
  | skip {s} : Exec m .skip s s
  | grow {s} : Exec m .skip s (s++[0])
  | cut {s} : Exec m .skip (s++[0]) s
  | push {a : List ℕ} {s x b} (h : top b x ≤ m) :
      Exec m (.push a.length b) (a++x::s) (a++top b x::s)
  | pop {a : List ℕ} {s x} : Exec m (.pop a.length) (a++x::s) (a++(x/2)::s)
  | pad {s t p} (h : Exec m p (s++[0]) (t++[0])) : Exec m p s t
  | seq {p q s t r} (v : Exec m p s t) (w : Exec m q t r) : Exec m (.seq p q) s r
  | yes {p q s t i e} (a : Peek.eval e (get s i)) (v : Exec m p s t) :
      Exec m (.branch i e p q) s t
  | no {p q s t i e} (a : Peek.eval e (get s i) = false) (v : Exec m q s t) :
      Exec m (.branch i e p q) s t
  | done {p s i e} (a : Peek.eval e (get s i) = false) : Exec m (.loop i e p) s s
  | again {p s t r i e} (a : Peek.eval e (get s i)) (v : Exec m p s t)
      (w : Exec m (.loop i e p) t r) : Exec m (.loop i e p) s r

def Cmd.under : Cmd → Cmd
  | .skip => .skip
  | .push i b => .push (i+1) b
  | .pop i => .pop (i+1)
  | .seq p q => .seq p.under q.under
  | .branch i e p q => .branch (i+1) e p.under q.under
  | .loop i e p => .loop (i+1) e p.under

end Bit

end WilliamsSSE.Paper.Machine
end
