import Paper.RegisterSize

/-! # Finite register programs

Inputs, loop counters and accumulators have ordinary binary encodings.
In the loop body the argument encodes the old input, index and accumulator.
A table binds a procedure for the preceding level of the same computation.
Its contents at level zero are empty. Only the entries actually queried
need be evaluated. The depth d of a table satisfies 2^d ≤ m. -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}

inductive Op
  | add | sub | mul | div | mod | pow | pair | left | right

def Op.apply : Op → ℕ → ℕ → ℕ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | .pow, x, y => x ^ y
  | .pair, x, y => Nat.pair x y
  | .left, x, _ => x.unpair.1
  | .right, x, _ => x.unpair.2

inductive Term
  | input
  | lit (c : ℕ)
  | binary (o : Op) (u v : Term)
  | zero (u v w : Term)
  | bind (u v : Term)
  | loop (count init body : Term)
  | ask (index : Term)
  | outer (u : Term)
  | table (depth index step : Term)

inductive Run (m : ℕ) : Env → Term → ℕ → ℕ → Prop
  | input {E x} (s : x ≤ m) : Run m E .input x x
  | lit {E x c} (s : x ≤ m) (t : c ≤ m) : Run m E (.lit c) x c
  | binary {E x y z u v} (o : Op) (h : Run m E u x y) (k : Run m E v x z)
      (s : o.apply y z ≤ m) : Run m E (.binary o u v) x (o.apply y z)
  | yes {E x y u v w} (h : Run m E u x 0) (k : Run m E v x y) :
      Run m E (.zero u v w) x y
  | no {E x y z u v w} (h : Run m E u x z) (t : z ≠ 0) (k : Run m E w x y) :
      Run m E (.zero u v w) x y
  | bind {E x y z u v} (h : Run m E u x y) (k : Run m E v y z) :
      Run m E (.bind u v) x z
  | loop {E x d u v w} (a : ℕ → ℕ) (c : Run m E u x d) (h : Run m E v x (a 0))
      (k : ∀ i, i<d → Run m E w (Nat.pair x (Nat.pair i (a i))) (a (i+1))) :
      Run m E (.loop u v w) x (a d)
  | ask {E M x i z u} (h : Run m (M :: E) u x i) (r : M i z) (b : z ≤ m) :
      Run m (M :: E) (.ask u) x z
  | outer {E x y u} (h : Run m E.tail u x y) : Run m E (.outer u) x y
  | table {E x d i y u v w} (T : ℕ → Cells) (empty : ∀ k r, ¬ T 0 k r)
      (h : Run m E u x d) (j : Run m E v x i) (cap : 2^d ≤ m)
      (s : ∀ l, l ≤ d → ∀ k r, T (l+1) k r →
        Run m (T l :: E) w (Nat.pair x (Nat.pair l k)) r)
      (out : T (d+1) i y) : Run m E (.table u v w) x y

variable {m l x y : ℕ} {u : Term} {E : Env}

theorem Run.mono (h : Run m E u x y) (v : m ≤ l) : Run l E u x y := by
  induction h with
  | input t => exact .input (t.trans v)
  | lit t s => exact .lit (t.trans v) (s.trans v)
  | binary o _ _ s p q => exact .binary o p q (s.trans v)
  | yes _ _ p q => exact .yes p q
  | no _ t _ p q => exact .no p t q
  | bind _ _ p q => exact .bind p q
  | loop a _ _ _ p q k => exact .loop a p q k
  | ask _ r b p => exact .ask p r (b.trans v)
  | outer _ p => exact .outer p
  | table T e _ _ cap _ out p q k => exact .table T e p q (cap.trans v) k out

theorem Run.out (h : Run m E u x y) : y ≤ m := by
  induction h with
  | input t => exact t
  | lit _ s | binary _ _ _ s _ _ => exact s
  | yes _ _ _ q | no _ _ _ _ q | bind _ _ _ q => exact q
  | @loop _ x d u v w a _ _ _ _ q k =>
    cases d with
    | zero => exact q
    | succ d => exact k d (Nat.lt_succ_self _)
  | ask _ _ b _ => exact b
  | outer _ p => exact p
  | table _ _ _ _ _ _ out _ _ k => exact k _ le_rfl _ _ out

def Can (Γ : View X) (f : X → ℕ) : Prop :=
  ∃ u : Term, ∃ p : Polynomial ℕ, ∀ x, Run (2^p.eval (Γ.size x)) (Γ.env x) u (Γ.tag x) (f x)

def PSPACE (Γ : View X) (S : X → Prop) : Prop :=
  ∃ f : X → ℕ, Can Γ f ∧ ∀ x, S x ↔ f x = 0

end WilliamsSSE.Paper.Machine
end
