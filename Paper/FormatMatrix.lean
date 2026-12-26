import Paper.FormatSeries

/-! # A square matrix parser with exact re-encoding -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Binary.Format
open Polynomial
open ShortLag (digits)
variable {m n x y z : ℕ}

def parsed (y : ℕ) : WilliamsSSE.Square :=
  ⟨head y,Matrix.of fun i j =>
    fields (head y * head y) (tail y) (Address.pair (head y) (i,j))⟩

def rest (y : ℕ) := drop (tail y) (head y * head y)
def MatrixOK (y : ℕ) : Prop := FieldOK y ∧ Prefix (head y * head y) (tail y)

theorem stream_parsed (y : ℕ) :
    stream (parsed y) = fields (head y * head y) (tail y) := by
  funext i
  exact congrArg (fields (head y * head y) (tail y))
    ((Address.pair (head y)).apply_symm_apply i)

theorem MatrixOK.rebuild (h : MatrixOK y) : write (parsed y) (rest y) = y := by
  unfold write rest
  rw [stream_parsed]
  exact (congrArg (push (head y)) h.2.rebuild).trans h.1

theorem matrix_written (A : WilliamsSSE.Square) (t : ℕ) : MatrixOK (write A t) := by
  rw [MatrixOK,order,write,tail_push]
  exact ⟨pushed _ _,prefix_encode _ _⟩

theorem parsed_written (A : WilliamsSSE.Square) (t : ℕ) :
    parsed (write A t) = A ∧ rest (write A t) = t :=
  write_injective _ _ (matrix_written A t).rebuild

end WilliamsSSE.Paper.Machine.Binary.Format
end
