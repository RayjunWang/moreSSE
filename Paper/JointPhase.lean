import Paper.JointPrimitive

/-! # A whole comparison of marks can be tested at a single return -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

variable {p : ℕ}


def returnAt (g : I → ℕ) (A : Matrix I I ℕ) (p : ℕ) := block g 0 0 (A^p)

def Mark.phase (g : I → ℕ) (x : Mark A) := advance g x.U

theorem Mark.axes (c : Phases g A p) (x : Mark A) :
    Aligned g (x.phase g) x.U ∧
    Aligned (x.phase g) g (x.B^((p-1)*x.n)*x.V) :=
  (x.lag.raise c.positive).align (x.live.power p) c.returns

theorem Mark.arrive (c : Phases g A p) (x : Mark A) :
    Phases (x.phase g) x.B p :=
  x.lag.transfer_phases x.live c (x.axes c).1

def atPhase (c : Phases g A p) (x : Mark A) : Mark (returnAt g A p) :=
  let v := (x.arrive c).returns.filtered
  tagged (recurrent_block v (x.live.power p) 0)
    ((x.lag.raise c.positive).restrict c.returns.filtered v
      (x.axes c).1.filtered (x.axes c).2.filtered 0)

theorem phase_test (c : Phases g A p) (x y : Mark A) :
    Same x y ↔ Same (atPhase c x) (atPhase c y) := by
  have f := phase_reduction (compose (x.lag.delay ((p-1)*x.n)).flip y.lag) x.live y.live
    (x.arrive c) (y.arrive c) ((x.axes c).2.mul (y.axes c).1)
  rw [matched_mul 0 (x.axes c).2.filtered (y.axes c).1.filtered,Matrix.mul_assoc,undelay] at f
  exact f

end WilliamsSSE.Paper.Joint
end
