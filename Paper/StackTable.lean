import Paper.StackReturn

/-! # Table lookups and restoration of enclosing procedures -/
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

def run_query (w : Window) : Snap :=
  ⟨push (head w.e) (push (mark 15) w.r),
     push (head w.e) (push (head (tail w.e)) (push (head (tail (tail w.e)) - 1) (tail (tail (tail w.e))))),
     Nat.pair (head (tail w.e)) (Nat.pair (head (tail (tail w.e)) - 1) w.v)⟩

theorem ok_query (h : OpenWindow n s w) :
    VisibleState n s fun x => run_query (w x) :=
  ⟨h.e.head.push ((Easy.lit (mark 15)).push h.r),
     h.e.head.push (h.e.tail.head.push (h.e.tail.tail.head.dec.push h.e.tail.tail.tail)),
     h.e.tail.head.pair (h.e.tail.tail.head.dec.pair h.v)⟩

def run_revert (w : Window) : Snap :=
  ⟨w.r,
     push (head w.e) (push (head (tail w.e)) (push (head (tail (tail w.e)) + 1) (tail (tail (tail w.e))))),
     w.v⟩

theorem ok_revert (h : OpenWindow n s w) :
    VisibleState n s fun x => run_revert (w x) :=
  ⟨h.r,
     h.e.head.push (h.e.tail.head.push (h.e.tail.tail.head.inc.push h.e.tail.tail.tail)),
     h.v⟩

def run_restore (w : Window) : Snap :=
  ⟨tail (tail (tail w.r)),
     push (head w.r) (push (head (tail w.r)) (push (head (tail (tail w.r))) w.e)),
     w.v⟩

theorem ok_restore (h : OpenWindow n s w) :
    VisibleState n s fun x => run_restore (w x) :=
  ⟨h.r.tail.tail.tail,
     h.r.head.push (h.r.tail.head.push (h.r.tail.tail.head.push h.e)),
     h.v⟩

def run_seek (w : Window) : Snap :=
  ⟨push (head w.r) (push (mark 18) (push (head (tail w.r)) (push (head (tail (tail w.r))) (push w.v (tail (tail (tail w.r))))))),
     w.e,
     head (tail (tail w.r))⟩

theorem ok_seek (h : OpenWindow n s w) :
    VisibleState n s fun x => run_seek (w x) :=
  ⟨h.r.head.push ((Easy.lit (mark 18)).push (h.r.tail.head.push (h.r.tail.tail.head.push (h.v.push h.r.tail.tail.tail)))),
     h.e,
     h.r.tail.tail.head⟩

def run_enter (w : Window) : Snap :=
  ⟨push (head w.r) (push (mark 19) (tail (tail (tail w.r)))),
     push (head w.r) (push (head (tail w.r)) (push (head (tail (tail w.r))) w.e)),
     Nat.pair (head (tail w.r)) (Nat.pair (head (tail (tail w.r))) w.v)⟩

theorem ok_enter (h : OpenWindow n s w) :
    VisibleState n s fun x => run_enter (w x) :=
  ⟨h.r.head.push ((Easy.lit (mark 19)).push h.r.tail.tail.tail),
     h.r.head.push (h.r.tail.head.push (h.r.tail.tail.head.push h.e)),
     h.r.tail.head.pair (h.r.tail.tail.head.pair h.v)⟩

def run_leave (w : Window) : Snap :=
  ⟨w.r,
     tail (tail (tail w.e)),
     w.v⟩

theorem ok_leave (h : OpenWindow n s w) :
    VisibleState n s fun x => run_leave (w x) :=
  ⟨h.r,
     h.e.tail.tail.tail,
     h.v⟩

end Bit

end WilliamsSSE.Paper.Machine
end
