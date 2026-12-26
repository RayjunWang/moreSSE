import Paper.HeadPush

/-! # A finite controller implementing the stack instruction table -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

inductive Control (R : Type) (k : ℕ)
  | ready (next : Option R)
  | finish (next : Option R) (pending : Edit k)
  | halt (b : Bool)
  deriving Fintype

def issue (q : Option R) (read : Bool) (p : Plan k) : Move (Control R k) k :=
  (.finish q p.2,read,p.1)

def action (g : Gate R k) (v : Visible k) : Move (Control R k) k :=
  match g with
  | .halt => (.halt (decide (v 0 = .blank)),false,none)
  | .go q => issue (some q) false (none,none)
  | .push i b q => issue (some q) false (push i b (v i))
  | .pop i q => issue (some q) false (pop i (v i))
  | .branch i e q r => issue (some (if test (v i) e then q else r)) false (none,none)

def compile (M : Device R k) : Program (Control R k) k where
  entry := .ready none
  transition
    | .ready none, none, _ => some (.ready (some M.entry),false,none)
    | .ready none, some b, v => some (issue none true (push 0 b (v 0)))
    | .ready (some q), _, v => some (action (M.gate q) v)
    | .finish q u, _, _ => some (.ready q,false,u)
    | .halt _, _, _ => none
  answer
    | .halt b => b
    | _ => false

def frame (q : Option R) (l : List Bool) (w : Bank k) : Frame (Control R k) k :=
  ⟨.ready q,l,stored w⟩

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
