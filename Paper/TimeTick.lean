import Paper.TapeCompiled

/-! # Execution deadlines in the binary-stack language -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m d i j k l x y z : ℕ} {s t r : List ℕ} {p q : Cmd}

/-- A deadline in single-bit machine steps. Each test and control
transfer costs one. Explicit trailing empty stacks require no step. -/
inductive Tick : ℕ → Cmd → List ℕ → List ℕ → Prop
  | skip {s : List ℕ} : Tick 1 .skip s s
  | grow {s : List ℕ} : Tick 1 .skip s (s++[0])
  | cut {s : List ℕ} : Tick 1 .skip (s++[0]) s
  | push {a : List ℕ} {s : List ℕ} {x : ℕ} {b : Bool} :
      Tick 1 (.push a.length b) (a++x::s) (a++top b x::s)
  | pop {a : List ℕ} {s : List ℕ} {x : ℕ} :
      Tick 1 (.pop a.length) (a++x::s) (a++(x/2)::s)
  | pad {m : ℕ} {s t : List ℕ} {p : Cmd}
      (h : Tick m p (s++[0]) (t++[0])) : Tick m p s t
  | seq {i j : ℕ} {p q : Cmd} {s t r : List ℕ}
      (v : Tick i p s t) (w : Tick j q t r) : Tick (i+j+1) (.seq p q) s r
  | yes {d i : ℕ} {p q : Cmd} {s t : List ℕ} {e : Peek}
      (a : e.eval (get s i)) (v : Tick d p s t) :
      Tick (d+1) (.branch i e p q) s t
  | no {d i : ℕ} {p q : Cmd} {s t : List ℕ} {e : Peek}
      (a : e.eval (get s i) = false) (v : Tick d q s t) :
      Tick (d+1) (.branch i e p q) s t
  | done {i : ℕ} {p : Cmd} {s : List ℕ} {e : Peek}
      (a : e.eval (get s i)=false) : Tick 1 (.loop i e p) s s
  | again {i j k : ℕ} {p : Cmd} {s t r : List ℕ} {e : Peek}
      (a : e.eval (get s k)) (v : Tick i p s t) (w : Tick j (.loop k e p) t r) :
      Tick (i+j+1) (.loop k e p) s r
  | mono {m d : ℕ} {p : Cmd} {s t : List ℕ}
      (v : Tick m p s t) (h : m≤d) : Tick d p s t

theorem Tick.under (v : Tick m p s t) (x : ℕ) : Tick m p.under (x::s) (x::t) := by
  induction v with
  | skip => exact .skip
  | grow => exact .grow
  | @cut s => exact .cut (s:=x::s)
  | @push a _ _ _ => exact .push (a:=x::a)
  | @pop a _ _ => exact .pop (a:=x::a)
  | pad _ a => exact .pad a
  | seq _ _ a c => exact .seq a c
  | yes e _ a => exact .yes e a
  | no e _ a => exact .no e a
  | done e => exact .done e
  | again e _ _ a c => exact .again e a c
  | mono _ e a => exact .mono a e

end WilliamsSSE.Paper.Fast
end
