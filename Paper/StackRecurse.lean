import Paper.StackImmediate

/-! # Transition equations for instruction codes 4 through 8 -/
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

theorem fetch_bind :
    step m (picture (pair 4 j::s) e x) =
      run_bind ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_bind :
    step m (picture (program (.bind p q)::s) e x) =
      picture (program p::program q::s) e x := by
  rw [program,fetch_bind]
  simp [run_bind,picture]
  rfl

theorem fetch_loop :
    step m (picture (pair 5 j::s) e x) =
      run_loop ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_loop :
    step m (picture (program (.loop p q u)::s) e x) =
      picture (program p::mark 12::program q::program u::x::s) e x := by
  rw [program,fetch_loop]
  simp [run_loop,picture]
  rfl

theorem fetch_ask :
    step m (picture (pair 6 j::s) e x) =
      run_ask ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_ask :
    step m (picture (program (.ask p)::s) e x) =
      picture (program p::mark 14::s) e x := by
  rw [program,fetch_ask]
  simp [run_ask,picture]
  rfl

theorem fetch_outer :
    step m (picture (pair 7 j::s) e x) =
      run_outer ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_outer_empty :
    step m (picture (program (.outer p)::s) [] x) =
      picture (program p::s) [] x := by
  rw [program,fetch_outer]
  simp [run_outer,picture,show pack []=0 from rfl]
  rfl

theorem on_outer_bound :
    step m (picture (program (.outer p)::s) (w::y::d::e) x) =
      picture (program p::mark 16::w::y::d::s) e x := by
  rw [program,fetch_outer]
  simp [run_outer,picture,(pack_pos _ _).ne']
  rfl

theorem fetch_table :
    step m (picture (pair 8 j::s) e x) =
      run_table ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_table :
    step m (picture (program (.table p q u)::s) e x) =
      picture (program p::mark 17::program q::program u::x::s) e x := by
  rw [program,fetch_table]
  simp [run_table,picture]
  rfl

end Bit

end WilliamsSSE.Paper.Machine
end
