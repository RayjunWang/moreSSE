import Paper.TimeCutStep
import Paper.TimeClassLabel
import Paper.DeleteUpdate

/-! # One state of the deletion loop with its current two vertex orders -/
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

structure Problem where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  [oi : LinearOrder I]
  [oj : LinearOrder J]
  A : Matrix I I ℕ
  B : Matrix J J ℕ
  U : Matrix I J ℤ

attribute [instance] Problem.fi Problem.fj Problem.oi Problem.oj

def instanceOf {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (A : Matrix I I ℕ) (B : Matrix J J ℕ) (U : Matrix I J ℤ) : Problem := ⟨I,J,A,B,U⟩

namespace Problem

def dim (C : Problem) := Fintype.card C.I + Fintype.card C.J

def left (C : Problem) (t : C.I) :=
  instanceOf (lastFactor C.A t * firstFactor C.A t) C.B (ints (lastFactor C.A t)*C.U)

def right (C : Problem) (t : C.J) :=
  instanceOf C.A (lastFactor C.B t * firstFactor C.B t) (C.U*ints (firstFactor C.B t))

def step (C : Problem) :=
  if h : (transient (ints C.A)).Nonempty then C.left ((transient (ints C.A)).min' h)
  else if h : (transient (ints C.B)).Nonempty then C.right ((transient (ints C.B)).min' h)
  else C

def run (C : Problem) : ℕ → Problem
  | 0 => C
  | k+1 => (run C k).step

def finish (C : Problem) := Prescription.classes (Prescription.relabel Stair.test) C.A C.B C.U

theorem left_lt (C : Problem) (t : C.I) : (C.left t).dim < C.dim :=
  Nat.add_lt_add_right (Fintype.card_subtype_lt (p:=fun i => i ≠ t) (x:=t) (by simp)) _

theorem right_lt (C : Problem) (t : C.J) : (C.right t).dim < C.dim :=
  Nat.add_lt_add_left (Fintype.card_subtype_lt (p:=fun j => j ≠ t) (x:=t) (by simp)) _

theorem run_succ (C : Problem) (n : ℕ) : C.run (n+1) = C.step.run n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih

theorem run_fixed {C : Problem} (h : C.step=C) (n : ℕ) : C.run n=C := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,h]

end Problem

end Reduction

end WilliamsSSE.Paper.Fast
end
