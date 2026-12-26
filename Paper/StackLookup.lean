import Paper.StackUnwind

/-! # Transition equations for instruction codes 14 through 19 -/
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

theorem fetch_query :
    step m (picture (pair 14 j::s) e x) =
      run_query ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_query :
    step m (picture (mark 14::s) (program u::x::(d+1)::e) i) =
      picture (program u::mark 15::s) (program u::x::d::e) (pair x (pair d i)) := by
  rw [mark,fetch_query]
  simp [run_query,picture]
  exact ⟨rfl,rfl⟩

theorem fetch_revert :
    step m (picture (pair 15 j::s) e x) =
      run_revert ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_revert :
    step m (picture (mark 15::s) (program u::x::d::e) y) =
      picture s (program u::x::(d+1)::e) y := by
  rw [mark,fetch_revert]
  simp [run_revert,picture]
  rfl

theorem fetch_restore :
    step m (picture (pair 16 j::s) e x) =
      run_restore ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_restore :
    step m (picture (mark 16::w::y::d::s) e z) =
      picture s (w::y::d::e) z := by
  rw [mark,fetch_restore]
  simp [run_restore,picture]
  rfl

theorem fetch_seek :
    step m (picture (pair 17 j::s) e x) =
      run_seek ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_seek :
    step m (picture (mark 17::program q::program u::x::s) e d) =
      picture (program q::mark 18::program u::x::d::s) e x := by
  rw [mark,fetch_seek]
  simp [run_seek,picture]
  rfl

theorem fetch_enter :
    step m (picture (pair 18 j::s) e x) =
      run_enter ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_enter :
    step m (picture (mark 18::program u::x::d::s) e i) =
      picture (program u::mark 19::s) (program u::x::d::e) (pair x (pair d i)) := by
  rw [mark,fetch_enter]
  simp [run_enter,picture]
  exact ⟨rfl,rfl⟩

theorem fetch_leave :
    step m (picture (pair 19 j::s) e x) =
      run_leave ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_leave :
    step m (picture (mark 19::s) (program u::x::d::e) y) =
      picture s e y := by
  rw [mark,fetch_leave]
  simp [run_leave,picture]

end Bit

end WilliamsSSE.Paper.Machine
end
