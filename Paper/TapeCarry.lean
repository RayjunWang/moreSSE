import Paper.TapeReserve

/-! # Propagating a carry or a borrow -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {m b d i j k x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {u : Bool}

def follows (u : Bool) : Peek := if u then .odd else .even
def changeBy (u : Bool) (x : ℕ) := if u then x+1 else x-1
def Legal (u : Bool) (x : ℕ) := u=true ∨ 0<x

theorem direct (v : (follows u).eval x = false) :
    top u (x/2) = changeBy u x := by
  cases u <;> simp [follows,Peek.eval,top,changeBy] at v ⊢ <;> omega

theorem carried (v : (follows u).eval x) (a : Legal u x) :
    0<x ∧ Legal u (x/2) ∧ top (!u) (changeBy u (x/2)) = changeBy u x := by
  cases u <;> simp [follows,Peek.eval,Legal,top,changeBy] at v a ⊢ <;> omega

theorem spare (x : ℕ) : changeBy u x ≤ max 1 (2*x) := by
  unfold changeBy; split <;> omega

def strips (u : Bool) := Cmd.loop 0 (follows u) (.seq (.pop 0) (.push 1 true))
def refill (u : Bool) := Cmd.loop 1 .nonempty (.seq (.pop 1) (.push 0 (!u)))
def turn (u : Bool) := Cmd.seq (.pop 0) (.push 0 u)
def count (u : Bool) := Cmd.seq (strips u) (.seq (turn u) (refill u))

theorem refill_step (v : (follows u).eval x) (a : Legal u x) (w : changeBy u x≤m)
    (q : Exec m (refill u) (changeBy u x::y::s) t) :
    Exec m (refill u) (changeBy u (x/2)::top true y::s) t := by
  obtain ⟨_,_,e⟩ := carried v a
  refine .again (by simp [get,Peek.eval,top]) (.seq (.pop (a:=[changeBy u (x/2)])) ?_) q
  rw [drop_top,← e]
  exact .push (a:=[]) (e.trans_le w)

end Bit

end WilliamsSSE.Paper.Machine
end
