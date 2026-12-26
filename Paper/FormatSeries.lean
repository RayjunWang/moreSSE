import Paper.BinaryInput

/-! # Canonical binary fields, even on arbitrary input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Binary.Format
open Polynomial
open ShortLag (digits)
variable {m n x y z : ℕ}

def FieldOK (y : ℕ) : Prop := push (head y) (tail y) = y
def Prefix (m y : ℕ) : Prop := ∀ i < m, FieldOK (drop y i)
def fields (m y : ℕ) (i : Fin m) := head (drop y i.val)

theorem pushed (x z : ℕ) : FieldOK (push x z) := by
  rw [FieldOK,head_push,tail_push]

theorem prefix_encode (f : Fin m → ℕ) (t : ℕ) : Prefix m (encode f t) := by
  induction m with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    rw [encode]
    intro i e
    cases i with
    | zero => exact pushed _ _
    | succ i =>
      rw [drop_push]
      exact ih _ i (Nat.lt_of_succ_lt_succ e)

theorem tail_drop (y m : ℕ) : drop (tail y) m = drop y (m+1) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg tail ih

theorem Prefix.rebuild (p : Prefix m y) : encode (fields m y) (drop y m) = y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    have u : Prefix m (tail y) := fun i h => by
      rw [tail_drop]
      exact p (i+1) (Nat.succ_lt_succ h)
    have v : Fin.tail (fields (m+1) y) = fields m (tail y) := by
      funext i
      exact congrArg head (tail_drop y i.val).symm
    rw [encode,v,← tail_drop,ih u]
    exact p 0 (Nat.zero_lt_succ _)

theorem fields_encode (f : Fin m → ℕ) (t : ℕ) : fields m (encode f t) = f :=
  funext (head_encode f t)

end WilliamsSSE.Paper.Machine.Binary.Format
end
