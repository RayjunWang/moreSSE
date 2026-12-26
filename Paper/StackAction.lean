import Paper.StackWindow

/-! # Values, branching and binary operations -/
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

def run_pass (w : Window) : Snap :=
  ⟨w.r,
     w.e,
     w.v⟩

theorem ok_pass (h : OpenWindow n s w) :
    VisibleState n s fun x => run_pass (w x) :=
  ⟨h.r,
     h.e,
     h.v⟩

def run_constant (w : Window) : Snap :=
  ⟨w.r,
     w.e,
     w.a⟩

theorem ok_constant (h : OpenWindow n s w) :
    VisibleState n s fun x => run_constant (w x) :=
  ⟨h.r,
     h.e,
     h.a⟩

def run_binary (w : Window) : Snap :=
  ⟨push ((w.a).unpair.2).unpair.1 (push (mark 9) (push (w.a).unpair.1 (push ((w.a).unpair.2).unpair.2 (push w.v w.r)))),
     w.e,
     w.v⟩

theorem ok_binary (h : OpenWindow n s w) :
    VisibleState n s fun x => run_binary (w x) :=
  ⟨h.a.right.left.push ((Easy.lit (mark 9)).push (h.a.left.push (h.a.right.right.push (h.v.push h.r)))),
     h.e,
     h.v⟩

def run_test (w : Window) : Snap :=
  ⟨push (w.a).unpair.1 (push (mark 11) (push ((w.a).unpair.2).unpair.1 (push ((w.a).unpair.2).unpair.2 (push w.v w.r)))),
     w.e,
     w.v⟩

theorem ok_test (h : OpenWindow n s w) :
    VisibleState n s fun x => run_test (w x) :=
  ⟨h.a.left.push ((Easy.lit (mark 11)).push (h.a.right.left.push (h.a.right.right.push (h.v.push h.r)))),
     h.e,
     h.v⟩

def run_bind (w : Window) : Snap :=
  ⟨push (w.a).unpair.1 (push (w.a).unpair.2 w.r),
     w.e,
     w.v⟩

theorem ok_bind (h : OpenWindow n s w) :
    VisibleState n s fun x => run_bind (w x) :=
  ⟨h.a.left.push (h.a.right.push h.r),
     h.e,
     h.v⟩

end Bit

end WilliamsSSE.Paper.Machine
end
