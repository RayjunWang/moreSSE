import Paper.StackAction

/-! # Recursion, lexical scope and table instructions -/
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

def run_loop (w : Window) : Snap :=
  ⟨push (w.a).unpair.1 (push (mark 12) (push ((w.a).unpair.2).unpair.1 (push ((w.a).unpair.2).unpair.2 (push w.v w.r)))),
     w.e,
     w.v⟩

theorem ok_loop (h : OpenWindow n s w) :
    VisibleState n s fun x => run_loop (w x) :=
  ⟨h.a.left.push ((Easy.lit (mark 12)).push (h.a.right.left.push (h.a.right.right.push (h.v.push h.r)))),
     h.e,
     h.v⟩

def run_ask (w : Window) : Snap :=
  ⟨push w.a (push (mark 14) w.r),
     w.e,
     w.v⟩

theorem ok_ask (h : OpenWindow n s w) :
    VisibleState n s fun x => run_ask (w x) :=
  ⟨h.a.push ((Easy.lit (mark 14)).push h.r),
     h.e,
     h.v⟩

def run_outer (w : Window) : Snap :=
  if w.e = 0 then
    ⟨push w.a w.r,
     w.e,
     w.v⟩
  else
    ⟨push w.a (push (mark 16) (push (head w.e) (push (head (tail w.e)) (push (head (tail (tail w.e))) w.r)))),
     tail (tail (tail w.e)),
     w.v⟩

theorem ok_outer (h : OpenWindow n s w) :
    VisibleState n s fun x => run_outer (w x) :=
  VisibleState.branch h.e
    ⟨h.a.push h.r,
     h.e,
     h.v⟩
    ⟨h.a.push ((Easy.lit (mark 16)).push (h.e.head.push (h.e.tail.head.push (h.e.tail.tail.head.push h.r)))),
     h.e.tail.tail.tail,
     h.v⟩

def run_table (w : Window) : Snap :=
  ⟨push (w.a).unpair.1 (push (mark 17) (push ((w.a).unpair.2).unpair.1 (push ((w.a).unpair.2).unpair.2 (push w.v w.r)))),
     w.e,
     w.v⟩

theorem ok_table (h : OpenWindow n s w) :
    VisibleState n s fun x => run_table (w x) :=
  ⟨h.a.left.push ((Easy.lit (mark 17)).push (h.a.right.left.push (h.a.right.right.push (h.v.push h.r)))),
     h.e,
     h.v⟩

end Bit

end WilliamsSSE.Paper.Machine
end
