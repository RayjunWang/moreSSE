import Paper.BoundarySurjection

/-! # A common normalizer and the difference of the two boundaries -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Boundary
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence
open Williams.Congruence.Character Williams.Congruence.Slots
open Matrix Polynomial
variable {q k n : ℕ} {l : Fin n ↪ ℕ}
  {z w u v : St (Polynomial ℤ)}
  {A B C D : Matrix (Fin n) (Fin n) (Polynomial ℤ)}
local notation "P" => Polynomial ℤ

theorem comparison (h : 0 < q) (A B : domain q n) (Z : St (RingAt q))
    (p : Displays (names n) z A.val) (r : Displays (names n) w B.val) :
    Character.omega (Truncation.reduce q) (aug h) Z Z z w =
      (boundary h n A).val * (boundary h n B).val⁻¹ := by
  have e := (projection_one _ (PolynomialCase.onto q) p).mpr A.property.2
  have f := (projection_one _ (PolynomialCase.onto q) r).mpr B.property.2
  have inv : strip (aug h) (push (Truncation.reduce q) w)⁻¹ =
      (strip (aug h) (push (Truncation.reduce q) w))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← strip_mul _ _ _ f,mul_inv_cancel,strip_one]
  change _ = (value h A).val * (value h B).val⁻¹
  rw [value_eq h A p,value_eq h B r,Character.omega,Character.comparison,
    mul_assoc Z⁻¹, (kernel_central e Z).eq,inv_mul_cancel_left,strip_mul _ _ _ e,inv]

/-- Vanishing does not depend on which display of the polynomial
matrix is provided. -/
theorem test (hk : 0 < k) (sz : 4 ≤ n) (A : domain (k+k) n)
    (p : Displays (names n) z A.val) (zero : PolynomialCase.value hk z = 1) :
    Depth.Word ((X:P)^k) A.val := by
  apply depth hk sz A
  apply Subtype.ext
  exact (value_eq _ A p).trans zero

end WilliamsSSE.Paper.Boundary
end
