import Paper.StackScope

/-! # Evaluating both operands and binding intermediate values -/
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
variable {H D D' M L : ℕ} {E : Env} {g : Cells}

theorem performs_binary (a : 400≤M) (v : program (.binary o p q)≤M)
    (b : x≤M) (c : y≤M) (d : z≤M) (h : o.apply y z≤M)
    (f : Performs M D e (program p) x y) (g : Performs M D' e (program q) x z) :
    Performs M (max D D'+12) e (program (.binary o p q)) x (o.apply y z) := by
  intro s H l r u
  have o₁ := number_le o a
  have o₂ : program q ≤ M := right_bound (right_bound (right_bound v))
  have j := (((l.cons b).cons o₂).cons o₁).mark (i:=9) a (by decide)
  have k := ((l.cons c).cons o₁).mark (i:=10) a (by decide)
  refine Walk.join (.one on_binary (l.cons v) r b (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (f _ H j r (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (.one on_operand j r c (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (g _ H k r (by simp only [List.length_cons];omega)) ?_
  exact .one (on_combine h) k r d (by simp only [List.length_cons];omega)

theorem performs_bind (v : program (.bind p q)≤M) (b : x≤M)
    (f : Performs M D e (program p) x y) (g : Performs M D' e (program q) y z) :
    Performs M (max D D'+12) e (program (.bind p q)) x z := by
  intro s H l r u
  refine Walk.join (.one on_bind (l.cons v) r b (by simp only [List.length_cons];omega)) ?_
  refine Walk.join (f _ H (l.cons (right_bound (right_bound v))) r
    (by simp only [List.length_cons];omega)) ?_
  exact g _ H l r (by omega)

end Bit

end WilliamsSSE.Paper.Machine
end
