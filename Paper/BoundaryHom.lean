import Paper.BoundaryMatrices

/-! # A multiplicative boundary on the full congruence subgroup -/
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

theorem central (h : 0 < q) (A : domain q n) :
    project (push (Truncation.reduce q) (lift h A)) = 1 :=
  (projection_one _ (PolynomialCase.onto q) (display h A)).mpr A.property.2

def value (h : 0 < q) (A : domain q n) : Layers.relativeGroup q h :=
  ⟨strip (aug h) (push (Truncation.reduce q) (lift h A)),
    strip_relative _ (central h A)⟩

theorem value_eq (h : 0 < q) (A : domain q n) (p : Displays (names n) z A.val) :
    (value h A).val = strip (aug h) (push (Truncation.reduce q) z) :=
  equal h (display h A) p

def boundary (h : 0 < q) (n : ℕ) : domain q n →* Layers.relativeGroup q h where
  toFun := value h
  map_one' := by
    apply Subtype.ext
    rw [value_eq h 1 (Displays.one _),map_one,strip_one]
    rfl
  map_mul' A B := by
    apply Subtype.ext
    rw [value_eq h (A*B) ((display h A).mul (display h B)),map_mul,
      strip_mul _ _ _ (central h A)]
    rfl

theorem depth (hk : 0 < k) (sz : 4 ≤ n) (A : domain (k+k) n)
    (zero : boundary (Nat.add_pos_left hk k) n A = 1) :
    Depth.Word ((X:P)^k) A.val := by
  exact PolynomialCase.depth hk (by simpa) (display (Nat.add_pos_left hk k) A)
    (entries A) (congrArg Subtype.val zero)

end WilliamsSSE.Paper.Boundary
end
