import Paper.TapeFields

/-! # A numeric instruction set for the term interpreter -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
open Binary (head tail push)
variable {i j k l d m r x y z w : ℕ} {s e t : List ℕ} {p q u : Term}

def number : Op → ℕ
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3
  | .mod => 4
  | .pow => 5
  | .pair => 6
  | .left => 7
  | .right => 8

open Nat (pair)

def program : Term → ℕ
  | .input => pair 0 0
  | .lit x => pair 1 x
  | .binary o p q => pair 2 (pair (number o) (pair (program p) (program q)))
  | .zero p q u => pair 3 (pair (program p) (pair (program q) (program u)))
  | .bind p q => pair 4 (pair (program p) (program q))
  | .loop p q u => pair 5 (pair (program p) (pair (program q) (program u)))
  | .ask p => pair 6 (program p)
  | .outer p => pair 7 (program p)
  | .table p q u => pair 8 (pair (program p) (pair (program q) (program u)))

def mark (i : ℕ) := pair i 0

def operation (o x y m : ℕ) : ℕ :=
  [x+y,x-y,x*y,x/y,x%y,min (x^y) m,pair x y,x.unpair.1,x.unpair.2][o]?.getD 0

theorem operation_apply (o : Op) (h : o.apply x y≤m) :
    operation (number o) x y m = o.apply x y := by
  cases o
  case pow => exact min_eq_left h
  all_goals rfl

def pack : List ℕ → ℕ
  | [] => 0
  | x::s => push x (pack s)

theorem pack_pos (x : ℕ) (s : List ℕ) : 0<pack (x::s) := by
  rw [pack,Binary.push]
  positivity

@[simp] theorem head_pack : head (pack (x::s))=x := Binary.head_push ..

@[simp] theorem tail_pack : tail (pack (x::s))=pack s := Binary.tail_push ..

structure Snap where
  control : ℕ
  env : ℕ
  value : ℕ

def blank : Snap := ⟨0,0,0⟩
def picture (s e : List ℕ) (x : ℕ) := Snap.mk (pack s) (pack e) x

end Bit

end WilliamsSSE.Paper.Machine
end
