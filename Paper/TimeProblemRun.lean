import Paper.TimeProblem

/-! # The bounded loop computes the original recursion and inherits its bounds -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams Williams.PositiveDelay
open Prescription (Stage Width height total)
namespace Reduction
namespace Problem
variable {C : Problem} {d a b n : ℕ}

theorem computed (C : Problem) (n : ℕ) (u : C.dim ≤ n) :
    (C.run n).finish = Prescription.remove (Prescription.relabel Stair.test) n C.A C.B C.U := by
  induction n generalizing C with
  | zero =>
    have z : IsEmpty C.I := Fintype.card_eq_zero_iff.mp (by unfold dim at u;omega)
    rw [run,Prescription.remove,finish,Prescription.classes,allTrue_iff]
    exact fun i => isEmptyElim i
  | succ n ih =>
    rw [run_succ,Prescription.remove]
    dsimp only
    by_cases e : (transient (ints C.A)).Nonempty
    · let i := (transient (ints C.A)).min' e
      have b : (C.left i).dim ≤ n := Nat.le_of_lt_succ ((C.left_lt i).trans_le u)
      rw [step,dif_pos e,dif_pos e]
      exact ih _ b
    rw [dif_neg e]
    by_cases h : (transient (ints C.B)).Nonempty
    · let j := (transient (ints C.B)).min' h
      have b : (C.right j).dim ≤ n := Nat.le_of_lt_succ ((C.right_lt j).trans_le u)
      rw [step,dif_neg e,dif_pos h,dif_pos h]
      exact ih _ b
    have f : C.step=C := by rw [step,dif_neg e,dif_neg h]
    rw [dif_neg h,f,run_fixed f]
    rfl

def Sized (C : Problem) (d a b : ℕ) := ∃ k, Stage C.A C.B C.U d a b k

theorem Sized.step (q : C.Sized d a b) : C.step.Sized d a b := by
  obtain ⟨k,t⟩ := q
  unfold Problem.step
  split
  next h => exact ⟨k+1,t.first_step ((transient (ints C.A)).min'_mem h)⟩
  split
  next h => exact ⟨k+1,t.last_step ((transient (ints C.B)).min'_mem h)⟩
  exact ⟨k,t⟩

theorem Sized.run (q : C.Sized d a b) (n : ℕ) : (C.run n).Sized d a b := by
  induction n with
  | zero => exact q
  | succ n ih => exact ih.step

theorem Sized.dim (q : C.Sized d a b) : C.dim ≤ d := by
  obtain ⟨k,t⟩ := q
  exact (Nat.le_add_right _ k).trans t.budget

end Problem

end Reduction

end WilliamsSSE.Paper.Fast
end
