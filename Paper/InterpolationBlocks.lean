import Paper.InterpolationLine

/-! # The two divisibilities in the triangular lift -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Interpolation
open Williams Williams.Rounding Williams.Crossing Matrix PowerSeries Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I]
  {k d n : ℕ} {r a b h R e u u₁ u₂ z τ s : ℝ}
local notation "M" => Matrix I I Rounding.S
local notation "G" => (Matrix I I Rounding.S)ˣ
local notation "PM" => Matrix I I (Polynomial ℝ)
local notation "J" => Set.Icc (0 : ℝ) 1
local notation "V" => I → ℝ
local notation "W" => I → Rounding.S
local notation "dim" => (Fintype.card I : ℝ)
variable {H₀ H₁ H D Z : Matrix I I Rounding.S} {v₀ v₁ v l : I → Rounding.S} {x₀ x₁ : I → ℝ} {c : Rounding.S}


variable {p q : Bridge.Board I} {z₀ : Bridge.Z}
  {t : Bridge.Calibration k p q z₀ h}
  {E F : (Matrix I I Rounding.S)ˣ} {x y : I → Rounding.S}

open Williams.Restriction.Truncation
variable {D₀ : Type} [AddCommGroup D₀] [Module Bridge.Z D₀]
  {g₀ g₁ : Bridge.Slots I → D₀}
  {U B : Matrix I I Bridge.Z} {a₀ : Matrix I Unit Bridge.Z}
  {b₀ : Matrix Unit I Bridge.Z}

omit [DecidableEq I] in
theorem blocks (e : Bridge.left U a₀ * p.matrix z₀ = q.matrix z₀ * Bridge.right B b₀) :
    U*p.input - q.input = (1-z₀) • a₀ ∧
    p.output - q.output*B = (1-z₀) • b₀ := by
  simp only [Bridge.left, Bridge.right,Bridge.Board.matrix,fromBlocks_multiply,
    Matrix.mul_neg,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.zero_mul,Matrix.mul_zero,zero_add] at e
  constructor
  · have f := congrArg Matrix.toBlocks₁₂ e
    simp only [toBlocks_fromBlocks₁₂] at f
    rw [sub_eq_add_neg,← f]
    abel
  · have f := congrArg Matrix.toBlocks₂₁ e
    simp only [toBlocks_fromBlocks₂₁] at f
    exact sub_eq_iff_eq_add'.mpr f

/-- A common lift, with all assertions evaluated on that choice of blocks.
The output block of a board carries the sign of the relation matrix. -/
structure Result (t : Bridge.Calibration k p q z₀ h) (g₀ g₁ : Bridge.Slots I → D₀) where
  U : Matrix I I Bridge.Z
  B : Matrix I I Bridge.Z
  a : Matrix I Unit Bridge.Z
  b : Matrix Unit I Bridge.Z
  left : Depth.Word ((Polynomial.X : Bridge.Z)^k) U
  right : Depth.Word ((Polynomial.X : Bridge.Z)^k) B
  firstJet : (reduce (2*k)).mapMatrix U = 1
  secondJet : (reduce (2*k)).mapMatrix B = 1
  relation : Bridge.left U a * p.matrix z₀ = q.matrix z₀ * Bridge.right B b
  action : Marks.cols g₁ (Bridge.left U a) = g₀
  entrance : U*p.input - q.input = (1-z₀) • a
  exit : p.output - q.output*B = (1-z₀) • b
  schur : Bridge.castM U * direct t.w p = direct t.w q * Bridge.castM B
  column : Spec t.r (Bridge.castM U) *ᵥ first t.f t.r p = first t.f t.r q
  nulls : ∃ x y, PositiveRow h (direct t.w p) x ∧ PositiveRow h (direct t.w q) y
  sign : ∀ x y, PositiveRow h (direct t.w p) x → PositiveRow h (direct t.w q) y →
    ∃ α : ℝ, 0 < α ∧ y ᵥ* Spec h (Bridge.castM U) = α • x

end WilliamsSSE.Paper.Interpolation
end
