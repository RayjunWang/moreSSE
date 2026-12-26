import Paper.TimePath

/-! # Single-step instructions at a control location -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m d i j k l x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {P : Cmd} {u : Bool} {l r : List Cmd} {e : Peek}

theorem go (a : Site P p l)
    (v : (dispatch P (p::l)).step (bank (width P) s)=some (pos P r s)) :
    Spent (compile P) 1 (pos P (p::l) s) (pos P r s) :=
  .one ((a.step s).trans v)

theorem test_yes {l' : List Cmd} (a : Site P p l)
    (h : dispatch P (p::l)=.branch (index P i) e (pc P r) (pc P l'))
    (z : i ≤ width P) (u : e.eval (get s i)) :
    Spent (compile P) 1 (pos P (p::l) s) (pos P r s) := by
  apply go a
  rw [h,Gate.step,if_pos (show e.eval (bank (width P) s (index P i)) by
    simpa only [bank,index_val z] using u)]
  rfl

theorem test_no {l' : List Cmd} (a : Site P p l)
    (h : dispatch P (p::l)=.branch (index P i) e (pc P l') (pc P r))
    (z : i ≤ width P) (u : e.eval (get s i) = false) :
    Spent (compile P) 1 (pos P (p::l) s) (pos P r s) := by
  apply go a
  have v : e.eval (bank (width P) s (index P i))=false := by
    simpa only [bank,index_val z] using u
  rw [h,Gate.step,v,if_neg (by decide : ¬ false=true)]
  rfl

theorem digit_up (a : Site P (.push s.length u) l) :
    Spent (compile P) 1 (pos P (.push s.length u::l) (s++x::t))
      (pos P l (s++top u x::t)) := by
  have h : s.length≤width P := a.size
  apply Spent.one
  rw [a.step,dispatch,Gate.step,bank_read h,bank_change h];rfl

theorem digit_down (a : Site P (.pop s.length) l) :
    Spent (compile P) 1 (pos P (.pop s.length::l) (s++x::t))
      (pos P l (s++(x/2)::t)) := by
  have h : s.length≤width P := a.size
  apply Spent.one
  rw [a.step,dispatch,Gate.step,bank_read h,bank_change h];rfl

end WilliamsSSE.Paper.Fast
end
