import Paper.FormatDigits
import Paper.RegisterTotals

/-! # Verification of all fields, both orders and the length header -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Binary.Format
open Polynomial
open ShortLag (digits)
variable {X Y : Type} {Γ : View X} {Δ : View Y} {a b : X → ℕ}

theorem matrix_test (p : Can Γ a) : Test Γ fun x => MatrixOK (a x) :=
  (field_test p).and
    (prefix_test ((head_access p).mul (head_access p)) (tail_access p))

theorem access_rest (p : Can Γ a) : Can Γ fun x => rest (a x) :=
  drop_access (tail_access p) ((head_access p).mul (head_access p))

theorem size_parsed (y : ℕ) :
    ShortLag.size (parsed y) = digits (head y) +
      ∑ i, digits (fields (head y * head y) (tail y) i) := by
  rw [ShortLag.size,← stream_length,stream_parsed]
  rfl

theorem access_size (p : Can Γ a) : Can Γ fun x => ShortLag.size (parsed (a x)) := by
  simp_rw [size_parsed]
  have n := head_access p
  apply (access_digits n).add
  apply (n.mul n).sumFin
  intro Y Δ v i e
  exact access_digits (head_access (drop_access ((tail_access p).pull v) e))

theorem format_test (p : Can Γ a) : Test Γ fun x => Valid (a x) := by
  have u := tail_access p
  have w := access_rest u
  exact (field_test p).and ((matrix_test u).and ((matrix_test w).and
    (((access_rest w).eq (.lit 1)).and
      ((head_access p).eq ((access_size u).add (access_size w))))))

end WilliamsSSE.Paper.Machine.Binary.Format
end
