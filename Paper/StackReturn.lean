import Paper.StackEntry

/-! # Continuation frames and iteration -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}
variable {c₀ e₀ v₀ lim arg : X → ℕ}
open Binary (head tail push)
variable {w : X → Window}

def run_operand (w : Window) : Snap :=
  ⟨push (head (tail w.r)) (push (mark 10) (push (head w.r) (push w.v (tail (tail (tail w.r)))))),
     w.e,
     head (tail (tail w.r))⟩

theorem ok_operand (h : OpenWindow n s w) :
    VisibleState n s fun x => run_operand (w x) :=
  ⟨h.r.tail.head.push ((Easy.lit (mark 10)).push (h.r.head.push (h.v.push h.r.tail.tail.tail))),
     h.e,
     h.r.tail.tail.head⟩

def run_combine (w : Window) : Snap :=
  ⟨tail (tail w.r),
     w.e,
     operation (head w.r) (head (tail w.r)) w.v w.m⟩

theorem ok_combine (h : OpenWindow n s w) :
    VisibleState n s fun x => run_combine (w x) :=
  ⟨h.r.tail.tail,
     h.e,
     h.r.tail.head.operation h.v h.r.head h.m⟩

def run_choose (w : Window) : Snap :=
  if w.v = 0 then
    ⟨push (head w.r) (tail (tail (tail w.r))),
     w.e,
     head (tail (tail w.r))⟩
  else
    ⟨push (head (tail w.r)) (tail (tail (tail w.r))),
     w.e,
     head (tail (tail w.r))⟩

theorem ok_choose (h : OpenWindow n s w) :
    VisibleState n s fun x => run_choose (w x) :=
  VisibleState.branch h.v
    ⟨h.r.head.push h.r.tail.tail.tail,
     h.e,
     h.r.tail.tail.head⟩
    ⟨h.r.tail.head.push h.r.tail.tail.tail,
     h.e,
     h.r.tail.tail.head⟩

def run_seed (w : Window) : Snap :=
  ⟨push (head w.r) (push (mark 13) (push (head (tail w.r)) (push (head (tail (tail w.r))) (push w.v (push 0 (tail (tail (tail w.r)))))))),
     w.e,
     head (tail (tail w.r))⟩

theorem ok_seed (h : OpenWindow n s w) :
    VisibleState n s fun x => run_seed (w x) :=
  ⟨h.r.head.push ((Easy.lit (mark 13)).push (h.r.tail.head.push (h.r.tail.tail.head.push (h.v.push ((Easy.lit 0).push h.r.tail.tail.tail))))),
     h.e,
     h.r.tail.tail.head⟩

def run_repeat (w : Window) : Snap :=
  if head (tail (tail w.r)) - (head (tail (tail (tail w.r)))) = 0 then
    ⟨tail (tail (tail (tail w.r))),
     w.e,
     w.v⟩
  else
    ⟨push (head w.r) (push (mark 13) (push (head w.r) (push (head (tail w.r)) (push (head (tail (tail w.r))) (push (head (tail (tail (tail w.r))) + 1) (tail (tail (tail (tail w.r))))))))),
     w.e,
     Nat.pair (head (tail w.r)) (Nat.pair (head (tail (tail (tail w.r)))) w.v)⟩

theorem ok_repeat (h : OpenWindow n s w) :
    VisibleState n s fun x => run_repeat (w x) :=
  VisibleState.branch (h.r.tail.tail.head.sub h.r.tail.tail.tail.head)
    ⟨h.r.tail.tail.tail.tail,
     h.e,
     h.v⟩
    ⟨h.r.head.push ((Easy.lit (mark 13)).push (h.r.head.push (h.r.tail.head.push (h.r.tail.tail.head.push (h.r.tail.tail.tail.head.inc.push h.r.tail.tail.tail.tail))))),
     h.e,
     h.r.tail.head.pair (h.r.tail.tail.tail.head.pair h.v)⟩

end Bit

end WilliamsSSE.Paper.Machine
end
