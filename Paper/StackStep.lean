import Paper.StackTable

/-! # The uniform transition on the control stack -/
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

def actions (w : Window) : List Snap :=
  [run_pass w,
   run_constant w,
   run_binary w,
   run_test w,
   run_bind w,
   run_loop w,
   run_ask w,
   run_outer w,
   run_table w,
   run_operand w,
   run_combine w,
   run_choose w,
   run_seed w,
   run_repeat w,
   run_query w,
   run_revert w,
   run_restore w,
   run_seek w,
   run_enter w,
   run_leave w]

theorem ok_actions (h : OpenWindow n s w) : Options n s fun x => actions (w x) :=
  .cons (ok_pass h)
    (.cons (ok_constant h)
    (.cons (ok_binary h)
    (.cons (ok_test h)
    (.cons (ok_bind h)
    (.cons (ok_loop h)
    (.cons (ok_ask h)
    (.cons (ok_outer h)
    (.cons (ok_table h)
    (.cons (ok_operand h)
    (.cons (ok_combine h)
    (.cons (ok_choose h)
    (.cons (ok_seed h)
    (.cons (ok_repeat h)
    (.cons (ok_query h)
    (.cons (ok_revert h)
    (.cons (ok_restore h)
    (.cons (ok_seek h)
    (.cons (ok_enter h)
    (.cons (ok_leave h) .nil)))))))))))))))))))

def step (m : ℕ) (a : Snap) :=
  (actions (viewAt m a))[(head a.control).unpair.1]?.getD blank

theorem VisibleState.step {a : X → Snap} (v : VisibleState n s a) (z : Easy n s lim) :
    VisibleState n s (fun x => Bit.step (lim x) (a x)) :=
  (ok_actions (v.window z)).read v.control.head.left

end Bit

end WilliamsSSE.Paper.Machine
end
