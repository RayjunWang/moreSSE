import Paper.StackStep

/-! # Locating the instruction at the head of the control stack -/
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

theorem fetch :
    step m (picture (pair i j::s) e x) =
      (actions ⟨pack s,pack e,x,j,m⟩)[i]?.getD blank := by
  simp [step,viewAt,picture]

end Bit

end WilliamsSSE.Paper.Machine
end
