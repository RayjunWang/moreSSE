import Paper.BinarySeries

/-! # Headers and row-order binary entries for a square matrix -/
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

def stream (A : WilliamsSSE.Square) (i : Fin (A.1*A.1)) : ℕ :=
  let z := (Address.pair A.1).symm i
  A.2 z.1 z.2

def write (A : WilliamsSSE.Square) (t : ℕ) := push A.1 (encode (stream A) t)

theorem order (A : WilliamsSSE.Square) (t : ℕ) : head (write A t) = A.1 := head_push ..

theorem skip (A : WilliamsSSE.Square) (t : ℕ) :
    drop (tail (write A t)) (A.1*A.1) = t := by
  rw [write,tail_push,drop_encode]

theorem entry (A : WilliamsSSE.Square) (t : ℕ) (i j : Fin A.1) :
    head (drop (tail (write A t)) (Address.pair A.1 (i,j)).val) = A.2 i j := by
  rw [write,tail_push,head_encode,stream,Equiv.symm_apply_apply]

theorem stream_length (A : WilliamsSSE.Square) :
    (∑ i, digits (stream A i)) = ∑ i, ∑ j, digits (A.2 i j) := by
  rw [← Fintype.sum_prod_type' (f:=fun i j => digits (A.2 i j))]
  exact Equiv.sum_comp (Address.pair A.1).symm (fun z => digits (A.2 z.1 z.2))

theorem write_bounds (A : WilliamsSSE.Square) (t : ℕ) :
    2^(ShortLag.size A)*t ≤ write A t ∧ write A t+1 ≤ 2^(3*ShortLag.size A)*(t+1) := by
  have z := encode_bounds (stream A) t
  dsimp only at z
  rw [stream_length] at z
  have y := push_bounds A.1 (encode (stream A) t)
  rw [ShortLag.size,pow_add,Nat.mul_add 3,pow_add,Nat.mul_assoc,Nat.mul_assoc _ _ (t+1)]
  exact ⟨(Nat.mul_le_mul_left _ z.1).trans y.1,
    Nat.le_trans y.2 (Nat.mul_le_mul_left _ z.2)⟩

end Binary

end WilliamsSSE.Paper.Machine
end
