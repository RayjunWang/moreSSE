import Paper.RegisterTable

/-! # A deterministic interpreter and the shape of its call tree -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}

/-- The second and third fields are observations, unnecessary for evaluation. -/
structure Result where
  value : ℕ
  height : ℕ
  calls : ℕ

namespace Result

def one (y : ℕ) : Result := ⟨y,1,1⟩

def next (a : Result) : Result := ⟨a.value,a.height+1,a.calls+1⟩

def thenDo (a b : Result) : Result :=
  ⟨b.value,max a.height b.height,a.calls+b.calls⟩

def mix (a b : Result) (o : Op) : Result :=
  ⟨o.apply a.value b.value,max a.height b.height+1,a.calls+b.calls+1⟩

def repeatAt (step : ℕ → ℕ → Result) (seed : Result) : ℕ → Result
  | 0 => seed
  | d+1 =>
    let a := repeatAt step seed d
    a.thenDo (step d a.value)

end Result

abbrev Tape := List (ℕ → Result)

def Tape.read (e : Tape) (i : ℕ) := (e.headD (fun _ => Result.one 0)) i

/-- The preceding function is a procedure with the level decremented.
Calling it recomputes the requested value. No table is allocated. -/
def invoke (w : Tape → ℕ → Result) (e : Tape) (x : ℕ) : ℕ → ℕ → Result
  | 0 => fun _ => .one 0
  | l+1 => fun i => w (invoke w e x l :: e) (Nat.pair x (Nat.pair l i))

def Term.eval : Term → Tape → ℕ → Result
  | .input, _, x => .one x
  | .lit c, _, _ => .one c
  | .binary o p q, e, x => (p.eval e x).mix (q.eval e x) o
  | .zero p q r, e, x =>
    let v := p.eval e x
    (v.thenDo (if v.value=0 then q.eval e x else r.eval e x)).next
  | .bind p q, e, x =>
    let v := p.eval e x
    (v.thenDo (q.eval e v.value)).next
  | .loop p q r, e, x =>
    let d := p.eval e x
    (d.thenDo (Result.repeatAt
      (fun i y => r.eval e (Nat.pair x (Nat.pair i y))) (q.eval e x) d.value)).next
  | .outer p, e, x => (p.eval e.tail x).next
  | .ask p, e, x =>
    let v := p.eval e x
    (v.thenDo (Tape.read e v.value)).next
  | .table p q r, e, x =>
    let d := p.eval e x
    let i := q.eval e x
    (d.thenDo (i.thenDo (invoke r.eval e x (d.value+1) i.value))).next

def Term.usage : Term → Polynomial ℕ
  | .input | .lit _ => 1
  | .binary _ p q | .bind p q => p.usage + q.usage + 1
  | .zero p q r | .loop p q r => p.usage + q.usage + r.usage + 1
  | .outer p | .ask p => p.usage + 1
  | .table p q r => p.usage + q.usage + (Polynomial.X+1)*r.usage + 1

/-- Work bounds count calls, including recomputation inside nested queries. -/
def Valid (m t : ℕ) (r : Result) (y : ℕ) :=
  r.value=y ∧ r.height≤t ∧ r.calls ≤ (m+4)^t

def Fits (m t : ℕ) (E : Env) (e : Tape) :=
  List.Forall₂ (fun M a => ∀ i y, M i y → Valid m t (a i) y) E e

end WilliamsSSE.Paper.Machine
end
