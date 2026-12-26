import Paper.StackBound

/-! # Interpreting the procedure environment -/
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

inductive Binds (M D : ℕ) : Env → List ℕ → Prop
  | nil : Binds M D [] []
  | more {E : Env} {e : List ℕ} {g : Cells} {u : Term} {x d : ℕ}
      (old : Binds M D E e)
      (query : ∀ i y, g i y →
        Performs M D (program u::x::d::e) (mark 14) i y) :
      Binds M D (g::E) (program u::x::d::e)

theorem Binds.mono (v : Binds M D E e) (w : D ≤ D') : Binds M D' E e := by
  induction v with
  | nil => exact .nil
  | more _ g ih => exact .more ih fun _ _ h => (g _ _ h).mono w

theorem Binds.query (v : Binds M D (g::E) e) (r : g i y) :
    Performs M D e (mark 14) i y := by
  cases v with
  | more _ q => exact q _ _ r

theorem source (h : Run m E p x y) : x≤m := by
  induction h with
  | input z | lit z _ => exact z
  | binary _ _ _ _ a _ | yes _ _ a _ | no _ _ _ a _ | bind _ _ a _
  | loop _ _ _ _ a _ _ | ask _ _ _ a | outer _ a | table _ _ _ _ _ _ _ a _ _ => exact a

def cost : Term → Polynomial ℕ
  | .input | .lit _ => C 12
  | .binary _ p q | .bind p q => cost p + cost q + C 12
  | .zero p q u | .loop p q u => cost p + cost q + cost u + C 12
  | .ask p | .outer p => cost p + C 12
  | .table p q u =>
    cost p + cost q + (Polynomial.X+1) * (cost u + C 12) + C 12

theorem left_bound (h : pair x y≤m) : x≤m := (Nat.left_le_pair ..).trans h
theorem right_bound (h : pair x y≤m) : y≤m := (Nat.right_le_pair ..).trans h

theorem triple (h : pair i (pair (program p) (pair (program q) (program u))) ≤ M) :
    program p≤M ∧ program q≤M ∧ program u≤M :=
  ⟨left_bound (right_bound h),left_bound (right_bound (right_bound h)),
   right_bound (right_bound (right_bound h))⟩

end Bit

end WilliamsSSE.Paper.Machine
end
