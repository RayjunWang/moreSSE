import Paper.BinaryPrefix

/-! # Reading, skipping, and bounding a sequence of fields -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
open ShortLag (digits)
namespace Binary
variable {m k l i j : ℕ} {A B : WilliamsSSE.Square}

def encode : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ → ℕ
  | 0, _, t => t
  | _+1, f, t => push (f 0) (encode (Fin.tail f) t)

def drop (y : ℕ) : ℕ → ℕ
  | 0 => y
  | k+1 => tail (drop y k)

theorem drop_le (y k : ℕ) : drop y k ≤ y := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (tail_le _).trans ih

theorem drop_push (x y k : ℕ) : drop (push x y) (k+1) = drop y k := by
  induction k with
  | zero => exact tail_push x y
  | succ k ih => exact congrArg tail ih

theorem drop_encode (f : Fin m → ℕ) (t : ℕ) : drop (encode f t) m = t := by
  induction m with
  | zero => rfl
  | succ m ih => rw [encode,drop_push,ih]

theorem head_encode (f : Fin m → ℕ) (t : ℕ) (i : Fin m) :
    head (drop (encode f t) i.val) = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [encode]
    cases i using Fin.cases with
    | zero => exact head_push _ _
    | succ i =>
      rw [Fin.val_succ,drop_push]
      exact ih _ _

theorem encode_bounds (f : Fin m → ℕ) (t : ℕ) :
    let d := ∑ i, digits (f i)
    2^d*t ≤ encode f t ∧ encode f t+1 ≤ 2^(3*d)*(t+1) := by
  induction m with
  | zero => simp [encode]
  | succ m ih =>
    simp only [Fin.sum_univ_succ,encode,Nat.mul_add 3,pow_add,Nat.mul_assoc]
    have h := push_bounds (f 0) (encode (Fin.tail f) t)
    exact ⟨(Nat.mul_le_mul_left _ (ih (Fin.tail f)).1).trans h.1,
      Nat.le_trans h.2 (Nat.mul_le_mul_left _ (ih (Fin.tail f)).2)⟩

end Binary

end WilliamsSSE.Paper.Machine
end
