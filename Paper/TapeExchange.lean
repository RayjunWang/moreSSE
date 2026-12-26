import Paper.TapeDispatch

/-! # Exchanging adjacent stacks with two empty temporary stacks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {m b d i j k x y z : ℕ} {s t r : List ℕ} {p q : Cmd}

def exchange (d : ℕ) : Cmd :=
  .seq (route 0 (d+3) (.push (d+2)))
    (.seq (route 1 (d+3) (.push 0)) (route (d+2) (d+3) (.push 1)))

theorem Exec.exchange_heads (a : 4*x+2≤m) (b : 4*y+2≤m) (h : s.length=d) :
    Exec m (exchange d) (x::y::s) (y::x::s) := by
  subst d
  refine .pad (.seq (t:=0::y::(s++[x])) ?_ (.seq (t:=y::0::(s++[x])) ?_ ?_))
  · exact (Slot.head (y::(s++[0]))).move (((Slot.endSlot s).tail y).tail 0)
      rfl (by simp) a
  · exact ((Slot.head (s++[x])).tail 0).move (Slot.head (0::(s++[x])))
      rfl (by simp) b
  exact (((Slot.endSlot s).tail 0).tail y).move ((Slot.head (s++[0])).tail y)
    rfl (by simp) a

def clear : Cmd := .loop 0 .nonempty (.pop 0)

theorem Exec.clear_head (x : ℕ) : Exec m clear (x::s) (0::s) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases k : x=0
    · subst x; exact .done rfl
    exact .again (decide_eq_true k) (.pop (a:=[])) (ih (x/2) (by omega))

end Bit

end WilliamsSSE.Paper.Machine
end
