import Paper.StackRecurse

/-! # Transition equations for instruction codes 9 through 13 -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
open Binary (head tail push)
variable {i j k l d m r x y z w : ℕ} {s e t : List ℕ} {p q u : Term}
open Nat (pair)
variable {o : Op}

theorem fetch_operand :
    step m (picture (pair 9 j::s) e x) =
      run_operand ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_operand :
    step m (picture (mark 9::number o::program q::x::s) e y) =
      picture (program q::mark 10::number o::y::s) e x := by
  rw [mark,fetch_operand]
  simp [run_operand,picture]
  rfl

theorem fetch_combine :
    step m (picture (pair 10 j::s) e x) =
      run_combine ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_combine (h : o.apply y z ≤ m) :
    step m (picture (mark 10::number o::y::s) e z) =
      picture s e (o.apply y z) := by
  rw [mark,fetch_combine]
  simp [run_combine,picture,operation_apply o h]

theorem fetch_choose :
    step m (picture (pair 11 j::s) e x) =
      run_choose ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_choose_yes :
    step m (picture (mark 11::program q::program u::x::s) e 0) =
      picture (program q::s) e x := by
  rw [mark,fetch_choose]
  simp [run_choose,picture]
  rfl

theorem on_choose_no (h : z≠0) :
    step m (picture (mark 11::program q::program u::x::s) e z) =
      picture (program u::s) e x := by
  rw [mark,fetch_choose]
  simp [run_choose,picture,h]
  rfl

theorem fetch_seed :
    step m (picture (pair 12 j::s) e x) =
      run_seed ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_seed :
    step m (picture (mark 12::program q::program u::x::s) e d) =
      picture (program q::mark 13::program u::x::d::0::s) e x := by
  rw [mark,fetch_seed]
  simp [run_seed,picture]
  rfl

theorem fetch_repeat :
    step m (picture (pair 13 j::s) e x) =
      run_repeat ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_repeat_end :
    step m (picture (mark 13::program u::x::d::d::s) e y) =
      picture s e y := by
  rw [mark,fetch_repeat]
  simp [run_repeat,picture]

theorem on_repeat_more (h : i<d) :
    step m (picture (mark 13::program u::x::d::i::s) e y) =
      picture (program u::mark 13::program u::x::d::(i+1)::s) e (pair x (pair i y)) := by
  rw [mark,fetch_repeat]
  simp [run_repeat,picture,(Nat.sub_pos_of_lt h).ne']
  rfl

end Bit

end WilliamsSSE.Paper.Machine
end
