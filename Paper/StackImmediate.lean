import Paper.StackFetch

/-! # Transition equations for instruction codes 0 through 3 -/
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

theorem fetch_pass :
    step m (picture (pair 0 j::s) e x) =
      run_pass ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_pass :
    step m (picture (program .input::s) e x) =
      picture s e x := by
  rw [program,fetch_pass]
  simp [run_pass,picture]

theorem fetch_constant :
    step m (picture (pair 1 j::s) e x) =
      run_constant ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_constant :
    step m (picture (program (.lit y)::s) e x) =
      picture s e y := by
  rw [program,fetch_constant]
  simp [run_constant,picture]

theorem fetch_binary :
    step m (picture (pair 2 j::s) e x) =
      run_binary ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_binary :
    step m (picture (program (.binary o p q)::s) e x) =
      picture (program p::mark 9::number o::program q::x::s) e x := by
  rw [program,fetch_binary]
  simp [run_binary,picture]
  rfl

theorem fetch_test :
    step m (picture (pair 3 j::s) e x) =
      run_test ⟨pack s,pack e,x,j,m⟩ := by
  rw [fetch]
  rfl

theorem on_test :
    step m (picture (program (.zero p q u)::s) e x) =
      picture (program p::mark 11::program q::program u::x::s) e x := by
  rw [program,fetch_test]
  simp [run_test,picture]
  rfl

end Bit

end WilliamsSSE.Paper.Machine
end
